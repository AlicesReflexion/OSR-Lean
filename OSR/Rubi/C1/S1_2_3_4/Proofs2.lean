module

public import OSR.Toolkit.LinearCombinationRoots
public import OSR.Toolkit.LinearCombination
public import OSR.Toolkit.WeakerConditions
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Basic.Real.Sign
public import OSR.Calculus
public import OSR.Decide
public import OSR.Expr
public import OSR.FractionalPower.Functions
public import OSR.FractionalPower.InverseFunctions
public import OSR.FractionalPower.RealCounterexample
public import OSR.FractionalPower.Semantics
public import OSR.FractionalPower.Toolkit
public import OSR.FractionalPower.TrinomialToolkit
public import OSR.IntegrationFindings
public import OSR.IntegrationNum1.Provenance
public import OSR.Interp
public import OSR.Registry
public import OSR.Rewrite
public import OSR.Rubi.C1.S1.Lemmas
public import OSR.Rubi.C1.S1_2.Lemmas
public import OSR.Rubi.C1.S1_2_1_2.Stated
public import OSR.Rubi.C1.S1_2_3_4.Stated
public import OSR.Rubi.Stated.Common
public import OSR.Rule
public import OSR.SymDeriv
public import OSR.Toolkit.ComplexSquareRoots
public import OSR.Toolkit.IntegerLiterals
public import OSR.Toolkit.IntegerPowers
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.Provenance
public import OSR.Toolkit.ReductionFormula
public import OSR.Toolkit.Statements
public import OSR.Toolkit.Syntax
public import OSR.Toolkit.TrinomialProducts
public import OSRTest.Calculus
public import OSR.Toolkit.HalfPower
public import OSR.Toolkit.LinearCombinationNear
public import OSR.Toolkit.PowerSplit

@[expose] public section
noncomputable section

/-! # Rubi section 1.2.3.4: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S1_2_3_4

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
attribute [local simp] _root_.OSR.FractionalPower.CondF _root_.OSR.FractionalPower.DefinedF _root_.OSR.FractionalPower.evalF _root_.OSR.FractionalPower.PowerExt.real _root_.OSR.FractionalPower.PowerExt.complex _root_.OSR.Interp.real
  _root_.OSR.Interp.complex Function.update _root_.OSR.Toolkit.Statements.trinomialWeight_coeff _root_.OSR.Toolkit.Statements.trinomialWeight_weight
  _root_.OSR.Toolkit.Statements.trinomial _root_.OSR.Toolkit.Statements.xn _root_.OSR.Toolkit.Statements.total _root_.OSR.Rubi.S1_2_1_2.rule1

/-- 1.2.3.4 #35 with the numerator split: at `f = -1`, `m = 1/2` and `x = -1` the integrand is
defined, but the first integral contains `x^(1/2)`. -/
theorem rule33_weight_fractional_counterexample_real : ¬rule33_weight.HoldsF .real := by
  intro h
  let env : String → ℝ := fun s => if s = "f" then -1 else if s = "m" then 1/2 else if s = "b" then
    1 else if s = "n" then 1 else if s = "n2" then 2 else if s = "p" then -2 else 0
  have hcs : ∀ c ∈ rule33_weight.conditions, FractionalPower.CondF Interp.real FractionalPower.PowerExt.real env c := by
    simp [rule33_weight, env]
    exact ⟨⟨1, (intValue?_eq _ _).2 (by simp)⟩, -2, (intValue?_eq _ _).2 (by norm_num)⟩
  have hF : ∀ᶠ v in 𝓝 (-1 : ℝ), FractionalPower.DefinedF Interp.real FractionalPower.PowerExt.real (Function.update env "x" v)
      rule33_weight.body := by
    simp [rule33_weight, env]
    have hne : ∀ᶠ x in 𝓝 (-1 : ℝ), x ≠ 0 := eventually_ne_nhds (by norm_num)
    exact ⟨⟨S1_2.real_neg.mono fun x hx => Or.inl hx, hne.mono fun x hx => Or.inr ⟨hx, 1, by norm_num⟩⟩,
      ⟨hne.mono fun x hx => Or.inr ⟨hx, 1, by norm_num⟩,
        hne.mono fun x hx => Or.inr ⟨hx, 2, by norm_num⟩⟩,
      hne.mono fun x hx => Or.inr ⟨hx, -2, by norm_num⟩⟩
  have hI := ((h env hcs (-1) hF).1 _ List.mem_cons_self).self_of_nhds
  simp [rule33_weight, env] at hI
  exact hI.1.elim (by norm_num) (S1.not_int (1) 2 (by norm_num) (by norm_num))

/-- The same constants over `ℂ`, where the powers are principal. -/
theorem rule33_weight_fractional_counterexample_complex : ¬rule33_weight.HoldsF .complex := by
  intro h
  let env : String → ℂ := fun s => if s = "f" then -1 else if s = "m" then 1/2 else if s = "b" then
    1 else if s = "n" then 1 else if s = "n2" then 2 else if s = "p" then -2 else 0
  have hcs : ∀ c ∈ rule33_weight.conditions, FractionalPower.CondF Interp.complex FractionalPower.PowerExt.complex env c := by
    simp [rule33_weight, env]
    exact ⟨⟨1, (intValue?_eq _ _).2 (by simp)⟩, -2, (intValue?_eq _ _).2 (by norm_num)⟩
  have hF : ∀ᶠ v in 𝓝 (-1 : ℂ), FractionalPower.DefinedF Interp.complex FractionalPower.PowerExt.complex (Function.update env "x" v)
      rule33_weight.body := by
    simp [rule33_weight, env]
    have hne : ∀ᶠ x in 𝓝 (-1 : ℂ), x ≠ 0 := eventually_ne_nhds (by norm_num)
    exact ⟨⟨S1_2.complex_neg.mono fun x hx => Or.inl hx, hne.mono fun x hx => Or.inr
      ⟨hx, 1, by norm_num⟩⟩,
      ⟨hne.mono fun x hx => Or.inr ⟨hx, 1, by norm_num⟩,
        hne.mono fun x hx => Or.inr ⟨hx, 2, by norm_num⟩⟩,
      hne.mono fun x hx => Or.inr ⟨hx, -2, by norm_num⟩⟩
  have hI := ((h env hcs (-1) hF).1 _ List.mem_cons_self).self_of_nhds
  simp [rule33_weight, env] at hI
  exact hI.1.elim S1.neg_one_notMem (S1.not_int (1) 2 (by norm_num) (by norm_num))

/-- 1.2.3.4 #39 with the numerator split: at `f = -1`, `m = -3/2` and `x = -1` the integrand is
defined, but the first integral contains `x^(-3/2)`. -/
theorem rule37_weight_fractional_counterexample_real : ¬rule37_weight.HoldsF .real := by
  intro h
  let env : String → ℝ := fun s => if s = "f" then -1 else if s = "m" then -3/2 else if s = "b"
    then 1 else if s = "n" then 1 else if s = "n2" then 2 else if s = "p" then 1 else 0
  have hcs : ∀ c ∈ rule37_weight.conditions, FractionalPower.CondF Interp.real FractionalPower.PowerExt.real env c := by
    simp [rule37_weight, env]
    exact ⟨⟨1, (intValue?_eq _ _).2 (by simp)⟩, by norm_num, 1, (intValue?_eq _ _).2 (by simp)⟩
  have hF : ∀ᶠ v in 𝓝 (-1 : ℝ), FractionalPower.DefinedF Interp.real FractionalPower.PowerExt.real (Function.update env "x" v)
      rule37_weight.body := by
    simp [rule37_weight, env]
    have hne : ∀ᶠ x in 𝓝 (-1 : ℝ), x ≠ 0 := eventually_ne_nhds (by norm_num)
    exact ⟨⟨S1_2.real_neg.mono fun x hx => Or.inl hx, hne.mono fun x hx => Or.inr ⟨hx, 1, by norm_num⟩⟩,
      ⟨hne.mono fun x hx => Or.inr ⟨hx, 1, by norm_num⟩,
        hne.mono fun x hx => Or.inr ⟨hx, 2, by norm_num⟩⟩,
      hne.mono fun x hx => Or.inr ⟨hx, 1, by norm_num⟩⟩
  have hI := ((h env hcs (-1) hF).1 _ List.mem_cons_self).self_of_nhds
  simp [rule37_weight, env] at hI
  exact hI.1.elim (by norm_num) (S1.not_int (-3) 2 (by norm_num) (by norm_num))

/-- The same constants over `ℂ`, where the powers are principal. -/
theorem rule37_weight_fractional_counterexample_complex : ¬rule37_weight.HoldsF .complex := by
  intro h
  let env : String → ℂ := fun s => if s = "f" then -1 else if s = "m" then -3/2 else if s = "b"
    then 1 else if s = "n" then 1 else if s = "n2" then 2 else if s = "p" then 1 else 0
  have hcs : ∀ c ∈ rule37_weight.conditions, FractionalPower.CondF Interp.complex FractionalPower.PowerExt.complex env c := by
    simp [rule37_weight, env]
    exact ⟨⟨1, (intValue?_eq _ _).2 (by simp)⟩, by norm_num, 1, (intValue?_eq _ _).2 (by simp)⟩
  have hF : ∀ᶠ v in 𝓝 (-1 : ℂ), FractionalPower.DefinedF Interp.complex FractionalPower.PowerExt.complex (Function.update env "x" v)
      rule37_weight.body := by
    simp [rule37_weight, env]
    have hne : ∀ᶠ x in 𝓝 (-1 : ℂ), x ≠ 0 := eventually_ne_nhds (by norm_num)
    exact ⟨⟨S1_2.complex_neg.mono fun x hx => Or.inl hx, hne.mono fun x hx => Or.inr
      ⟨hx, 1, by norm_num⟩⟩,
      ⟨hne.mono fun x hx => Or.inr ⟨hx, 1, by norm_num⟩,
        hne.mono fun x hx => Or.inr ⟨hx, 2, by norm_num⟩⟩,
      hne.mono fun x hx => Or.inr ⟨hx, 1, by norm_num⟩⟩
  have hI := ((h env hcs (-1) hF).1 _ List.mem_cons_self).self_of_nhds
  simp [rule37_weight, env] at hI
  exact hI.1.elim S1.neg_one_notMem (S1.not_int (-3) 2 (by norm_num) (by norm_num))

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

/-- integration.rubi_1_2_3_4_r31 with non-degeneracy conditions (numerically checked) -/
def rule29_nondegenerate : CRule where
  id := "integration.rubi_1_2_3_4_r31_nondegenerate"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.4 (f x)^m (d+e x^n)^q (a+b x^n+c x^(2 n))^p:31"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m")) (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.var "n"))))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .mul (.var "c") (.pow (.var "x") (.var "n2")))) (.var "p")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.app2 .add (.var "m") (.int 1))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .mul (.var "c") (.pow (.var "x") (.app2 .mul (.int 2) (.var "n"))))) (.var "p"))) (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "e")) (.var "n")) (.var "p")) (.app2 .mul (.app2 .mul (.var "c") (.var "d")) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.var "n") (.app2 .add (.app2 .mul (.int 2) (.var "p")) (.int 1)))) (.int 1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.var "c") (.var "e")) (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "n")) (.var "p")) (.var "m")) (.int 1))) (.pow (.var "x") (.var "n"))))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.var "c") (.var "f")) (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "n")) (.var "p")) (.var "m")) (.int 1))) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.var "n") (.app2 .add (.app2 .mul (.int 2) (.var "p")) (.int 1)))) (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.var "n") (.var "p")) (.pow (.app2 .mul (.app2 .mul (.var "c") (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "n")) (.var "p")) (.var "m")) (.int 1))) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.var "n") (.app2 .add (.app2 .mul (.int 2) (.var "p")) (.int 1)))) (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m")) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .mul (.var "c") (.pow (.var "x") (.app2 .mul (.int 2) (.var "n"))))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 1))))) (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "a")) (.var "c")) (.var "d")) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.var "n") (.app2 .add (.app2 .mul (.int 2) (.var "p")) (.int 1)))) (.int 1))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "b")) (.var "e")) (.app2 .add (.var "m") (.int 1)))) (.app2 .mul (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "a")) (.var "c")) (.var "e")) (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "n")) (.var "p")) (.var "m")) (.int 1))) (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "d")) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.var "n") (.app2 .add (.app2 .mul (.int 2) (.var "p")) (.int 1)))) (.int 1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2))) (.var "e")) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.var "n") (.var "p"))) (.int 1)))) (.pow (.var "x") (.var "n"))))))]
  independent := ["a", "b", "c", "d", "e", "f", "m", "n", "n2", "p"]
  conditions := [.eq (.var "n2") (.app2 .mul (.int 2) (.var "n")),
    .ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0),
    .int (.var "n"),
    .gt (.var "n") (.int 0),
    .gt (.var "p") (.int 0),
    .ne (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "n")) (.var "p")) (.var "m")) (.int 1)) (.int 0),
    .ne (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.var "n") (.app2 .add (.app2 .mul (.int 2) (.var "p")) (.int 1)))) (.int 1)) (.int 0),
    .int (.var "p"),
    .ne (.app2 .mul (.app2 .mul (.app2 .mul (.var "c") (.var "f")) (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "n")) (.var "p")) (.var "m")) (.int 1))) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.var "n") (.app2 .add (.app2 .mul (.int 2) (.var "p")) (.int 1)))) (.int 1))) (.int 0)]
  priority := 12132
  description := "RUBI 1.2.3.4 #31"
  provenance := migrated "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.4 (f x)^m (d+e x^n)^q (a+b x^n+c x^(2 n))^p:31" "1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.4 (f x)^m (d+e x^n)^q (a+b x^n+c x^(2 n))^p.m#31"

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
theorem rule29_nondegenerate_real : rule29_nondegenerate.Holds .real := by
  show AntiderivRecHolds Interp.real "x" rule29_nondegenerate.conditions rule29_nondegenerate.body rule29_nondegenerate.result rule29_nondegenerate.integrals
  refine antiderivRec_open Calc.real _ (TrinomialProofs.explicitPart rule29_nondegenerate.result) (rule29_nondegenerate.integrals.head!.2)
    (TrinomialProofs.coefficient rule29_nondegenerate.result) (by decide) (by decide) (by decide) ?_
  intro env hcs t hF
  rcases hm : Interp.real.toInt? (env "m") with _ | m
  · have h := hF.self_of_nhds
    simp [rule29_nondegenerate, Defined, eval, hm] at h
  have em := (Interp.real.toInt?_eq _ _).mp hm
  rcases hn : Interp.real.toInt? (env "n") with _ | n
  · have h := hF.self_of_nhds
    simp [rule29_nondegenerate, Defined, eval, hn] at h
  have en := (Interp.real.toInt?_eq _ _).mp hn
  rcases hp : Interp.real.toInt? (env "p") with _ | p
  · have h := hF.self_of_nhds
    simp [rule29_nondegenerate, Defined, eval, hp] at h
  have ep := (Interp.real.toInt?_eq _ _).mp hp
  have hrel := hcs (.eq (.var "n2") (.app2 .mul (.int 2) (.var "n"))) (by simp [rule29_nondegenerate])
  simp [Cond.Holds, Defined, eval] at hrel
  have hn2 : Interp.real.toInt? (env "n2") = some (2*n) :=
    (Interp.real.toInt?_eq _ _).mpr (by rw [hrel,en]; exponentCast)
  have hx0 : Interp.real.toInt? (env "p" + -1) = some (p - 1) :=
    (Interp.real.toInt?_eq _ _).mpr (by simp only [ep]; exponentCast)
  have hx1 : Interp.real.toInt? ((2) * env "n") = some (2*n) :=
    (Interp.real.toInt?_eq _ _).mpr (by simp only [en]; exponentCast)
  have hx2 : Interp.real.toInt? (env "m" + (1)) = some (m + 1) :=
    (Interp.real.toInt?_eq _ _).mpr (by simp only [em]; exponentCast)
  have hx3 : Interp.real.toInt? ((env "m" + (1)) + (-1)) = some (m) :=
    (Interp.real.toInt?_eq _ _).mpr (by simp only [em]; exponentCast)
  have hx4 : Interp.real.toInt? (env "p" + (-1)) = some (p - 1) :=
    (Interp.real.toInt?_eq _ _).mpr (by simp only [ep]; exponentCast)
  have hx5 : Interp.real.toInt? (env "n" + (-1)) = some (n - 1) :=
    (Interp.real.toInt?_eq _ _).mpr (by simp only [en]; exponentCast)
  have hx6 : Interp.real.toInt? (((2) * env "n") + (-1)) = some (2*n - 1) :=
    (Interp.real.toInt?_eq _ _).mpr (by simp only [en]; exponentCast)
  have guard2 := hcs (.gt (.var "n") (.int 0)) (by simp [rule29_nondegenerate])
  simp [Cond.Holds, Defined, eval, Interp.real, en] at guard2
  have bound2 : (0) < n := by exact_mod_cast guard2
  have guard3 := hcs (.gt (.var "p") (.int 0)) (by simp [rule29_nondegenerate])
  simp [Cond.Holds, Defined, eval, Interp.real, ep] at guard3
  have bound3 : (0) < p := by exact_mod_cast guard3
  have guard7 := hcs (.ne (.app2 .mul (.app2 .mul (.app2 .mul (.var "c") (.var "f")) (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "n")) (.var "p")) (.var "m")) (.int 1))) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.var "n") (.app2 .add (.app2 .mul (.int 2) (.var "p")) (.int 1)))) (.int 1))) (.int 0)) (by simp [rule29_nondegenerate])
  simp [Cond.Holds, Defined, eval] at guard7
  have hdom := hF.self_of_nhds
  trinomialSimp [rule29_nondegenerate, Defined, eval, hm, hn, hp, hn2, hx0, hx1, hx2, hx3, hx4, hx5, hx6, Toolkit.real_zpow_two_mul] at hdom
  have htime : (n < 0 → t ≠ 0) := by clear * - hdom; tauto
  have htimeOk : t ≠ 0 ∨ 0 ≤ n := by by_cases h : n < 0; exact Or.inl (htime h); exact Or.inr (by omega)
  have hpoly : p < 0 → (env "a" + env "b"*t^n + env "c"*(t^n)^2) ≠ 0 := by clear * - hdom; tauto
  have hpolyOk : (env "a" + env "b"*t^n + env "c"*(t^n)^2) ≠ 0 ∨ 0 ≤ p := by by_cases h : p < 0; exact Or.inl (hpoly h); exact Or.inr (by omega)
  have hscale : m < 0 → env "f" ≠ 0 ∧ t ≠ 0 := by clear * - hdom; tauto
  have hscaleOk : env "f"*t ≠ 0 ∨ 0 ≤ m := by
    by_cases h : m < 0
    · exact Or.inl (mul_ne_zero (hscale h).1 (hscale h).2)
    · exact Or.inr (by omega)
  have htDouble : 2*n < 0 → t ≠ 0 := fun _ => htime (by omega)
  have hnextQ : p+1 < 0 → (env "a" + env "b"*t^n + env "c"*(t^n)^2) ≠ 0 := fun _ => hpoly (by omega)
  have hnextQOk : (env "a" + env "b"*t^n + env "c"*(t^n)^2) ≠ 0 ∨ 0 ≤ p+1 := hpolyOk.imp_right (by omega)
  have htDoubleOk : t ≠ 0 ∨ 0 ≤ 2*n := htimeOk.imp_right (by omega)
  have hscaleSplit : (env "f" ≠ 0 ∧ t ≠ 0) ∨ 0 ≤ m := hscaleOk.imp_left mul_ne_zero_iff.mp
  have hnextX : m+1 < 0 → env "f" ≠ 0 ∧ t ≠ 0 := fun _ => hscale (by omega)
  have hnextXOk : (env "f" ≠ 0 ∧ t ≠ 0) ∨ 0 ≤ m+1 := hscaleSplit.imp_right (by omega)
  have hpPositive : 0 ≤ p := by omega
  have hpPred : 0 ≤ p-1 := by omega
  have hpPredN : ¬ p-1 < 0 := by omega
  have hpPredR : 1 ≤ p := by omega
  have hpN : ¬p < 0 := by omega
  clear hF hcs
  repeat' casesm* _ ∧ _
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · trinomialSimp [rule29_nondegenerate, Defined, TrinomialProofs.explicitPart, TrinomialProofs.coefficient, eval, Expr.varList, hm, hn, hp, hn2, hx0, hx1, hx2, hx3, hx4, hx5, hx6, Toolkit.real_zpow_two_mul]
    all_goals repeat' apply And.intro
    all_goals domainConjunct
  · trinomialSimp [rule29_nondegenerate, Ok, TrinomialProofs.explicitPart, TrinomialProofs.coefficient, eval, Expr.varList, hm, hn, hp, hn2, hx0, hx1, hx2, hx3, hx4, hx5, hx6, Toolkit.real_zpow_two_mul]
    all_goals repeat' apply And.intro
    all_goals domainConjunct
  · trinomialSimp [rule29_nondegenerate, Defined, TrinomialProofs.explicitPart, TrinomialProofs.coefficient, eval, Expr.varList, hm, hn, hp, hn2, hx0, hx1, hx2, hx3, hx4, hx5, hx6, Toolkit.real_zpow_two_mul]
    all_goals repeat' apply And.intro
    all_goals domainConjunct
  · trinomialSimp [rule29_nondegenerate, Ok, TrinomialProofs.explicitPart, TrinomialProofs.coefficient, eval, Expr.varList, hm, hn, hp, hn2, hx0, hx1, hx2, hx3, hx4, hx5, hx6, Toolkit.real_zpow_two_mul]
    all_goals repeat' apply And.intro
    all_goals domainConjunct
  · trinomialSimp [rule29_nondegenerate, Defined, TrinomialProofs.explicitPart, TrinomialProofs.coefficient, eval, Expr.varList, hm, hn, hp, hn2, hx0, hx1, hx2, hx3, hx4, hx5, hx6, Toolkit.real_zpow_two_mul]
    all_goals repeat' apply And.intro
    all_goals domainConjunct
  · trinomialSimp [rule29_nondegenerate, TrinomialProofs.explicitPart, TrinomialProofs.coefficient, eval, d, hm, hn, hp, hn2, hx0, hx1, hx2, hx3, hx4, hx5, hx6, Toolkit.real_zpow_two_mul]
    rw [Toolkit.real_zpow_succ_of _ m hscaleOk]
    have hstep : (env "a" + env "b"*t^n + env "c"*(t^n)^2)^p = (env "a" + env "b"*t^n + env "c"*(t^n)^2)^(p-1)*(env "a" + env "b"*t^n + env "c"*(t^n)^2) := by
      simpa using Toolkit.real_zpow_succ_of (env "a" + env "b"*t^n + env "c"*(t^n)^2) (p-1) (Or.inr (by omega))
    rw [hstep]
    rw [TrinomialProofs.doublePred]
    generalize (env "f"*t)^m = M
    generalize (env "a" + env "b"*t^n + env "c"*(t^n)^2)^(p-1) = P
    have hnonzero : n ≠ 0 := by nonzeroExponent
    rw [← Toolkit.real_zpow_add_neg_one_mul _ n hnonzero htime]
    have hA : env "m" + env "n" * (2*env "p" + 1) + 1 ≠ 0 := by assumption
    have hB : 2 * env "n" * env "p" + env "m" + 1 ≠ 0 := by assumption
    have hAB := mul_ne_zero hA hB
    field_simp
    ring_nf at hA hB hAB ⊢
    field_simp (disch := first | assumption | (intro h; apply hA; linear_combination h) | (intro h; apply hB; linear_combination h) | (intro h; apply hAB; linear_combination h))
    ring1

end

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.IntegrationNum1.Helpers (migrated)

/-- integration.rubi_1_2_3_4_r32 with non-degeneracy conditions (numerically checked) -/
def rule30_nondegenerate : CRule where
  id := "integration.rubi_1_2_3_4_r32_nondegenerate"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.4 (f x)^m (d+e x^n)^q (a+b x^n+c x^(2 n))^p:32"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m")) (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.var "n"))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.var "n2")))) (.var "p")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.app2 .add (.var "m") (.int 1))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.app2 .mul (.int 2) (.var "n"))))) (.var "p"))) (.app2 .add (.app2 .mul (.app2 .mul (.var "c") (.var "d")) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.var "n") (.app2 .add (.app2 .mul (.int 2) (.var "p")) (.int 1)))) (.int 1))) (.app2 .mul (.app2 .mul (.app2 .mul (.var "c") (.var "e")) (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "n")) (.var "p")) (.var "m")) (.int 1))) (.pow (.var "x") (.var "n"))))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.var "c") (.var "f")) (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "n")) (.var "p")) (.var "m")) (.int 1))) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.var "n") (.app2 .add (.app2 .mul (.int 2) (.var "p")) (.int 1)))) (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "a")) (.var "n")) (.var "p")) (.pow (.app2 .mul (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "n")) (.var "p")) (.var "m")) (.int 1)) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.var "n") (.app2 .add (.app2 .mul (.int 2) (.var "p")) (.int 1)))) (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.app2 .mul (.int 2) (.var "n"))))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 1))))) (.app2 .add (.app2 .mul (.var "d") (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.var "n") (.app2 .add (.app2 .mul (.int 2) (.var "p")) (.int 1)))) (.int 1))) (.app2 .mul (.app2 .mul (.var "e") (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "n")) (.var "p")) (.var "m")) (.int 1))) (.pow (.var "x") (.var "n"))))))]
  independent := ["a", "c", "d", "e", "f", "m", "n", "n2", "p"]
  conditions := [.eq (.var "n2") (.app2 .mul (.int 2) (.var "n")),
    .int (.var "n"),
    .gt (.var "n") (.int 0),
    .gt (.var "p") (.int 0),
    .ne (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "n")) (.var "p")) (.var "m")) (.int 1)) (.int 0),
    .ne (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.var "n") (.app2 .add (.app2 .mul (.int 2) (.var "p")) (.int 1)))) (.int 1)) (.int 0),
    .int (.var "p"),
    .ne (.app2 .mul (.app2 .mul (.app2 .mul (.var "c") (.var "f")) (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "n")) (.var "p")) (.var "m")) (.int 1))) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.var "n") (.app2 .add (.app2 .mul (.int 2) (.var "p")) (.int 1)))) (.int 1))) (.int 0)]
  priority := 12147
  description := "RUBI 1.2.3.4 #32"
  provenance := migrated "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.4 (f x)^m (d+e x^n)^q (a+b x^n+c x^(2 n))^p:32" "1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.4 (f x)^m (d+e x^n)^q (a+b x^n+c x^(2 n))^p.m#32"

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
theorem rule30_nondegenerate_real : rule30_nondegenerate.Holds .real := by
  show AntiderivRecHolds Interp.real "x" rule30_nondegenerate.conditions rule30_nondegenerate.body rule30_nondegenerate.result rule30_nondegenerate.integrals
  refine antiderivRec_open Calc.real _ (TrinomialProofs.explicitPart rule30_nondegenerate.result) (rule30_nondegenerate.integrals.head!.2)
    (TrinomialProofs.coefficient rule30_nondegenerate.result) (by decide) (by decide) (by decide) ?_
  intro env hcs t hF
  rcases hm : Interp.real.toInt? (env "m") with _ | m
  · have h := hF.self_of_nhds
    simp [rule30_nondegenerate, Defined, eval, hm] at h
  have em := (Interp.real.toInt?_eq _ _).mp hm
  rcases hn : Interp.real.toInt? (env "n") with _ | n
  · have h := hF.self_of_nhds
    simp [rule30_nondegenerate, Defined, eval, hn] at h
  have en := (Interp.real.toInt?_eq _ _).mp hn
  rcases hp : Interp.real.toInt? (env "p") with _ | p
  · have h := hF.self_of_nhds
    simp [rule30_nondegenerate, Defined, eval, hp] at h
  have ep := (Interp.real.toInt?_eq _ _).mp hp
  have hrel := hcs (.eq (.var "n2") (.app2 .mul (.int 2) (.var "n"))) (by simp [rule30_nondegenerate])
  simp [Cond.Holds, Defined, eval] at hrel
  have hn2 : Interp.real.toInt? (env "n2") = some (2*n) :=
    (Interp.real.toInt?_eq _ _).mpr (by rw [hrel,en]; exponentCast)
  have hx0 : Interp.real.toInt? (env "p" + -1) = some (p - 1) :=
    (Interp.real.toInt?_eq _ _).mpr (by simp only [ep]; exponentCast)
  have hx1 : Interp.real.toInt? ((2) * env "n") = some (2*n) :=
    (Interp.real.toInt?_eq _ _).mpr (by simp only [en]; exponentCast)
  have hx2 : Interp.real.toInt? (env "m" + (1)) = some (m + 1) :=
    (Interp.real.toInt?_eq _ _).mpr (by simp only [em]; exponentCast)
  have hx3 : Interp.real.toInt? ((env "m" + (1)) + (-1)) = some (m) :=
    (Interp.real.toInt?_eq _ _).mpr (by simp only [em]; exponentCast)
  have hx4 : Interp.real.toInt? (env "p" + (-1)) = some (p - 1) :=
    (Interp.real.toInt?_eq _ _).mpr (by simp only [ep]; exponentCast)
  have hx5 : Interp.real.toInt? (((2) * env "n") + (-1)) = some (2*n - 1) :=
    (Interp.real.toInt?_eq _ _).mpr (by simp only [en]; exponentCast)
  have hx6 : Interp.real.toInt? (env "n" + (-1)) = some (n - 1) :=
    (Interp.real.toInt?_eq _ _).mpr (by simp only [en]; exponentCast)
  have guard1 := hcs (.gt (.var "n") (.int 0)) (by simp [rule30_nondegenerate])
  simp [Cond.Holds, Defined, eval, Interp.real, en] at guard1
  have bound1 : (0) < n := by exact_mod_cast guard1
  have guard2 := hcs (.gt (.var "p") (.int 0)) (by simp [rule30_nondegenerate])
  simp [Cond.Holds, Defined, eval, Interp.real, ep] at guard2
  have bound2 : (0) < p := by exact_mod_cast guard2
  have guard6 := hcs (.ne (.app2 .mul (.app2 .mul (.app2 .mul (.var "c") (.var "f")) (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "n")) (.var "p")) (.var "m")) (.int 1))) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.var "n") (.app2 .add (.app2 .mul (.int 2) (.var "p")) (.int 1)))) (.int 1))) (.int 0)) (by simp [rule30_nondegenerate])
  simp [Cond.Holds, Defined, eval] at guard6
  have hdom := hF.self_of_nhds
  trinomialSimp [rule30_nondegenerate, Defined, eval, hm, hn, hp, hn2, hx0, hx1, hx2, hx3, hx4, hx5, hx6, Toolkit.real_zpow_two_mul] at hdom
  have htime : (n < 0 → t ≠ 0) := by clear * - hdom; tauto
  have htimeOk : t ≠ 0 ∨ 0 ≤ n := by by_cases h : n < 0; exact Or.inl (htime h); exact Or.inr (by omega)
  have hpoly : p < 0 → (env "a" + env "c"*(t^n)^2) ≠ 0 := by clear * - hdom; tauto
  have hpolyOk : (env "a" + env "c"*(t^n)^2) ≠ 0 ∨ 0 ≤ p := by by_cases h : p < 0; exact Or.inl (hpoly h); exact Or.inr (by omega)
  have hscale : m < 0 → env "f" ≠ 0 ∧ t ≠ 0 := by clear * - hdom; tauto
  have hscaleOk : env "f"*t ≠ 0 ∨ 0 ≤ m := by
    by_cases h : m < 0
    · exact Or.inl (mul_ne_zero (hscale h).1 (hscale h).2)
    · exact Or.inr (by omega)
  have htDouble : 2*n < 0 → t ≠ 0 := fun _ => htime (by omega)
  have hnextQ : p+1 < 0 → (env "a" + env "c"*(t^n)^2) ≠ 0 := fun _ => hpoly (by omega)
  have hnextQOk : (env "a" + env "c"*(t^n)^2) ≠ 0 ∨ 0 ≤ p+1 := hpolyOk.imp_right (by omega)
  have htDoubleOk : t ≠ 0 ∨ 0 ≤ 2*n := htimeOk.imp_right (by omega)
  have hscaleSplit : (env "f" ≠ 0 ∧ t ≠ 0) ∨ 0 ≤ m := hscaleOk.imp_left mul_ne_zero_iff.mp
  have hnextX : m+1 < 0 → env "f" ≠ 0 ∧ t ≠ 0 := fun _ => hscale (by omega)
  have hnextXOk : (env "f" ≠ 0 ∧ t ≠ 0) ∨ 0 ≤ m+1 := hscaleSplit.imp_right (by omega)
  have hpPositive : 0 ≤ p := by omega
  have hpPred : 0 ≤ p-1 := by omega
  have hpPredN : ¬ p-1 < 0 := by omega
  have hpPredR : 1 ≤ p := by omega
  have hpN : ¬p < 0 := by omega
  clear hF hcs
  repeat' casesm* _ ∧ _
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · trinomialSimp [rule30_nondegenerate, Defined, TrinomialProofs.explicitPart, TrinomialProofs.coefficient, eval, Expr.varList, hm, hn, hp, hn2, hx0, hx1, hx2, hx3, hx4, hx5, hx6, Toolkit.real_zpow_two_mul]
    all_goals repeat' apply And.intro
    all_goals domainConjunct
  · trinomialSimp [rule30_nondegenerate, Ok, TrinomialProofs.explicitPart, TrinomialProofs.coefficient, eval, Expr.varList, hm, hn, hp, hn2, hx0, hx1, hx2, hx3, hx4, hx5, hx6, Toolkit.real_zpow_two_mul]
    all_goals repeat' apply And.intro
    all_goals domainConjunct
  · trinomialSimp [rule30_nondegenerate, Defined, TrinomialProofs.explicitPart, TrinomialProofs.coefficient, eval, Expr.varList, hm, hn, hp, hn2, hx0, hx1, hx2, hx3, hx4, hx5, hx6, Toolkit.real_zpow_two_mul]
    all_goals repeat' apply And.intro
    all_goals domainConjunct
  · trinomialSimp [rule30_nondegenerate, Ok, TrinomialProofs.explicitPart, TrinomialProofs.coefficient, eval, Expr.varList, hm, hn, hp, hn2, hx0, hx1, hx2, hx3, hx4, hx5, hx6, Toolkit.real_zpow_two_mul]
    all_goals repeat' apply And.intro
    all_goals domainConjunct
  · trinomialSimp [rule30_nondegenerate, Defined, TrinomialProofs.explicitPart, TrinomialProofs.coefficient, eval, Expr.varList, hm, hn, hp, hn2, hx0, hx1, hx2, hx3, hx4, hx5, hx6, Toolkit.real_zpow_two_mul]
    all_goals repeat' apply And.intro
    all_goals domainConjunct
  · trinomialSimp [rule30_nondegenerate, TrinomialProofs.explicitPart, TrinomialProofs.coefficient, eval, d, hm, hn, hp, hn2, hx0, hx1, hx2, hx3, hx4, hx5, hx6, Toolkit.real_zpow_two_mul]
    rw [Toolkit.real_zpow_succ_of _ m hscaleOk]
    have hstep : (env "a" + env "c"*(t^n)^2)^p = (env "a" + env "c"*(t^n)^2)^(p-1)*(env "a" + env "c"*(t^n)^2) := by
      simpa using Toolkit.real_zpow_succ_of (env "a" + env "c"*(t^n)^2) (p-1) (Or.inr (by omega))
    rw [hstep]
    rw [TrinomialProofs.doublePred]
    generalize (env "f"*t)^m = M
    generalize (env "a" + env "c"*(t^n)^2)^(p-1) = P
    have hnonzero : n ≠ 0 := by nonzeroExponent
    rw [← Toolkit.real_zpow_add_neg_one_mul _ n hnonzero htime]
    have hA : env "m" + env "n" * (2*env "p" + 1) + 1 ≠ 0 := by assumption
    have hB : 2 * env "n" * env "p" + env "m" + 1 ≠ 0 := by assumption
    have hAB := mul_ne_zero hA hB
    field_simp
    ring_nf at hA hB hAB ⊢
    field_simp (disch := first | assumption | (intro h; apply hA; linear_combination h) | (intro h; apply hB; linear_combination h) | (intro h; apply hAB; linear_combination h))
    ring1

end

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.IntegrationNum1.Helpers (migrated)

/-- integration.rubi_1_2_3_4_r35 with non-degeneracy conditions (numerically checked) -/
def rule33_nondegenerate : CRule where
  id := "integration.rubi_1_2_3_4_r35_nondegenerate"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.4 (f x)^m (d+e x^n)^q (a+b x^n+c x^(2 n))^p:35"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m")) (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.var "n"))))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .mul (.var "c") (.pow (.var "x") (.var "n2")))) (.var "p")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.app2 .mul (.var "f") (.var "x")) (.app2 .add (.var "m") (.int 1)))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .mul (.var "c") (.pow (.var "x") (.app2 .mul (.int 2) (.var "n"))))) (.app2 .add (.var "p") (.int 1)))) (.app2 .add (.app2 .add (.app2 .mul (.var "d") (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "a")) (.var "c")))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "b")) (.var "e"))) (.app2 .mul (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "d")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "a")) (.var "e"))) (.var "c")) (.pow (.var "x") (.var "n"))))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.var "f")) (.var "n")) (.app2 .add (.var "p") (.int 1))) (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c")))) (.int (-1)))) (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.var "n")) (.app2 .add (.var "p") (.int 1))) (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c")))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m")) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .mul (.var "c") (.pow (.var "x") (.app2 .mul (.int 2) (.var "n"))))) (.app2 .add (.var "p") (.int 1)))) (.app2 .add (.app2 .add (.app2 .mul (.var "d") (.app2 .add (.app2 .mul (.pow (.var "b") (.int 2)) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.var "n") (.app2 .add (.var "p") (.int 1)))) (.int 1))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "a")) (.var "c")) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.app2 .mul (.int 2) (.var "n")) (.app2 .add (.var "p") (.int 1)))) (.int 1))))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "b")) (.var "e")) (.app2 .add (.var "m") (.int 1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.var "c") (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.var "n") (.app2 .add (.app2 .mul (.int 2) (.var "p")) (.int 3)))) (.int 1))) (.app2 .add (.app2 .mul (.var "b") (.var "d")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "a")) (.var "e")))) (.pow (.var "x") (.var "n"))))))]
  independent := ["a", "b", "c", "d", "e", "f", "m", "n", "n2", "p"]
  conditions := [.eq (.var "n2") (.app2 .mul (.int 2) (.var "n")),
    .ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0),
    .int (.var "n"),
    .gt (.var "n") (.int 0),
    .gt (.int (-1)) (.var "p"),
    .int (.var "p"),
    .ne (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.var "f")) (.var "n")) (.app2 .add (.var "p") (.int 1))) (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c")))) (.int 0)]
  priority := 12168
  description := "RUBI 1.2.3.4 #35"
  provenance := migrated "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.4 (f x)^m (d+e x^n)^q (a+b x^n+c x^(2 n))^p:35" "1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.4 (f x)^m (d+e x^n)^q (a+b x^n+c x^(2 n))^p.m#35"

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
theorem rule33_nondegenerate_real : rule33_nondegenerate.Holds .real := by
  show AntiderivRecHolds Interp.real "x" rule33_nondegenerate.conditions rule33_nondegenerate.body rule33_nondegenerate.result rule33_nondegenerate.integrals
  refine antiderivRec_open Calc.real _ (TrinomialProofs.explicitPart rule33_nondegenerate.result) (rule33_nondegenerate.integrals.head!.2)
    (TrinomialProofs.coefficient rule33_nondegenerate.result) (by decide) (by decide) (by decide) ?_
  intro env hcs t hF
  rcases hm : Interp.real.toInt? (env "m") with _ | m
  · have h := hF.self_of_nhds
    simp [rule33_nondegenerate, Defined, eval, hm] at h
  have em := (Interp.real.toInt?_eq _ _).mp hm
  rcases hn : Interp.real.toInt? (env "n") with _ | n
  · have h := hF.self_of_nhds
    simp [rule33_nondegenerate, Defined, eval, hn] at h
  have en := (Interp.real.toInt?_eq _ _).mp hn
  rcases hp : Interp.real.toInt? (env "p") with _ | p
  · have h := hF.self_of_nhds
    simp [rule33_nondegenerate, Defined, eval, hp] at h
  have ep := (Interp.real.toInt?_eq _ _).mp hp
  have hrel := hcs (.eq (.var "n2") (.app2 .mul (.int 2) (.var "n"))) (by simp [rule33_nondegenerate])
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
  have hx4 : Interp.real.toInt? ((env "p" + (1)) + (-1)) = some (p) :=
    (Interp.real.toInt?_eq _ _).mpr (by simp only [ep]; exponentCast)
  have hx5 : Interp.real.toInt? (env "n" + (-1)) = some (n - 1) :=
    (Interp.real.toInt?_eq _ _).mpr (by simp only [en]; exponentCast)
  have hx6 : Interp.real.toInt? (((2) * env "n") + (-1)) = some (2*n - 1) :=
    (Interp.real.toInt?_eq _ _).mpr (by simp only [en]; exponentCast)
  have guard2 := hcs (.gt (.var "n") (.int 0)) (by simp [rule33_nondegenerate])
  simp [Cond.Holds, Defined, eval, Interp.real, en] at guard2
  have bound2 : (0) < n := by exact_mod_cast guard2
  have guard3 := hcs (.gt (.int (-1)) (.var "p")) (by simp [rule33_nondegenerate])
  simp [Cond.Holds, Defined, eval, Interp.real, ep] at guard3
  have bound3 : p < (-1) := by exact_mod_cast guard3
  have guard5 := hcs (.ne (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.var "f")) (.var "n")) (.app2 .add (.var "p") (.int 1))) (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c")))) (.int 0)) (by simp [rule33_nondegenerate])
  simp [Cond.Holds, Defined, eval] at guard5
  have hdom := hF.self_of_nhds
  trinomialSimp [rule33_nondegenerate, Defined, eval, hm, hn, hp, hn2, hx0, hx1, hx2, hx3, hx4, hx5, hx6, Toolkit.real_zpow_two_mul] at hdom
  have htime : (n < 0 → t ≠ 0) := by clear * - hdom; tauto
  have htimeOk : t ≠ 0 ∨ 0 ≤ n := by by_cases h : n < 0; exact Or.inl (htime h); exact Or.inr (by omega)
  have hpoly : p < 0 → (env "a" + env "b"*t^n + env "c"*(t^n)^2) ≠ 0 := by clear * - hdom; tauto
  have hpolyOk : (env "a" + env "b"*t^n + env "c"*(t^n)^2) ≠ 0 ∨ 0 ≤ p := by by_cases h : p < 0; exact Or.inl (hpoly h); exact Or.inr (by omega)
  have hscale : m < 0 → env "f" ≠ 0 ∧ t ≠ 0 := by clear * - hdom; tauto
  have hscaleOk : env "f"*t ≠ 0 ∨ 0 ≤ m := by
    by_cases h : m < 0
    · exact Or.inl (mul_ne_zero (hscale h).1 (hscale h).2)
    · exact Or.inr (by omega)
  have htDouble : 2*n < 0 → t ≠ 0 := fun _ => htime (by omega)
  have hnextQ : p+1 < 0 → (env "a" + env "b"*t^n + env "c"*(t^n)^2) ≠ 0 := fun _ => hpoly (by omega)
  have hnextQOk : (env "a" + env "b"*t^n + env "c"*(t^n)^2) ≠ 0 ∨ 0 ≤ p+1 := hpolyOk.imp_right (by omega)
  have htDoubleOk : t ≠ 0 ∨ 0 ≤ 2*n := htimeOk.imp_right (by omega)
  have hscaleSplit : (env "f" ≠ 0 ∧ t ≠ 0) ∨ 0 ≤ m := hscaleOk.imp_left mul_ne_zero_iff.mp
  have hnextX : m+1 < 0 → env "f" ≠ 0 ∧ t ≠ 0 := fun _ => hscale (by omega)
  have hnextXOk : (env "f" ≠ 0 ∧ t ≠ 0) ∨ 0 ≤ m+1 := hscaleSplit.imp_right (by omega)
  clear hF hcs
  repeat' casesm* _ ∧ _
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · trinomialSimp [rule33_nondegenerate, Defined, TrinomialProofs.explicitPart, TrinomialProofs.coefficient, eval, Expr.varList, hm, hn, hp, hn2, hx0, hx1, hx2, hx3, hx4, hx5, hx6, Toolkit.real_zpow_two_mul]
    all_goals repeat' apply And.intro
    all_goals domainConjunct
  · trinomialSimp [rule33_nondegenerate, Ok, TrinomialProofs.explicitPart, TrinomialProofs.coefficient, eval, Expr.varList, hm, hn, hp, hn2, hx0, hx1, hx2, hx3, hx4, hx5, hx6, Toolkit.real_zpow_two_mul]
    all_goals repeat' apply And.intro
    all_goals domainConjunct
  · trinomialSimp [rule33_nondegenerate, Defined, TrinomialProofs.explicitPart, TrinomialProofs.coefficient, eval, Expr.varList, hm, hn, hp, hn2, hx0, hx1, hx2, hx3, hx4, hx5, hx6, Toolkit.real_zpow_two_mul]
    all_goals repeat' apply And.intro
    all_goals domainConjunct
  · trinomialSimp [rule33_nondegenerate, Ok, TrinomialProofs.explicitPart, TrinomialProofs.coefficient, eval, Expr.varList, hm, hn, hp, hn2, hx0, hx1, hx2, hx3, hx4, hx5, hx6, Toolkit.real_zpow_two_mul]
    all_goals repeat' apply And.intro
    all_goals domainConjunct
  · trinomialSimp [rule33_nondegenerate, Defined, TrinomialProofs.explicitPart, TrinomialProofs.coefficient, eval, Expr.varList, hm, hn, hp, hn2, hx0, hx1, hx2, hx3, hx4, hx5, hx6, Toolkit.real_zpow_two_mul]
    all_goals repeat' apply And.intro
    all_goals domainConjunct
  · trinomialSimp [rule33_nondegenerate, TrinomialProofs.explicitPart, TrinomialProofs.coefficient, eval, d, hm, hn, hp, hn2, hx0, hx1, hx2, hx3, hx4, hx5, hx6, Toolkit.real_zpow_two_mul]
    rw [Toolkit.real_zpow_succ_of _ m hscaleOk]
    rw [Toolkit.real_zpow_succ_of _ p hpolyOk]
    rw [TrinomialProofs.doublePred]
    generalize (env "f"*t)^m = M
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

/-- integration.rubi_1_2_3_4_r36 with non-degeneracy conditions (numerically checked) -/
def rule34_nondegenerate : CRule where
  id := "integration.rubi_1_2_3_4_r36_nondegenerate"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.4 (f x)^m (d+e x^n)^q (a+b x^n+c x^(2 n))^p:36"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m")) (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.var "n"))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.var "n2")))) (.var "p")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.app2 .mul (.var "f") (.var "x")) (.app2 .add (.var "m") (.int 1)))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.app2 .mul (.int 2) (.var "n"))))) (.app2 .add (.var "p") (.int 1)))) (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.var "n"))))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "a")) (.var "f")) (.var "n")) (.app2 .add (.var "p") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "a")) (.var "n")) (.app2 .add (.var "p") (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.app2 .mul (.int 2) (.var "n"))))) (.app2 .add (.var "p") (.int 1)))) (.app2 .add (.app2 .mul (.var "d") (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.app2 .mul (.int 2) (.var "n")) (.app2 .add (.var "p") (.int 1)))) (.int 1))) (.app2 .mul (.app2 .mul (.var "e") (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.var "n") (.app2 .add (.app2 .mul (.int 2) (.var "p")) (.int 3)))) (.int 1))) (.pow (.var "x") (.var "n"))))))]
  independent := ["a", "c", "d", "e", "f", "m", "n", "n2", "p"]
  conditions := [.eq (.var "n2") (.app2 .mul (.int 2) (.var "n")),
    .int (.var "n"),
    .gt (.var "n") (.int 0),
    .gt (.int (-1)) (.var "p"),
    .int (.var "p"),
    .ne (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "a")) (.var "f")) (.var "n")) (.app2 .add (.var "p") (.int 1))) (.int 0)]
  priority := 12112
  description := "RUBI 1.2.3.4 #36"
  provenance := migrated "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.4 (f x)^m (d+e x^n)^q (a+b x^n+c x^(2 n))^p:36" "1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.4 (f x)^m (d+e x^n)^q (a+b x^n+c x^(2 n))^p.m#36"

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
theorem rule34_nondegenerate_real : rule34_nondegenerate.Holds .real := by
  show AntiderivRecHolds Interp.real "x" rule34_nondegenerate.conditions rule34_nondegenerate.body rule34_nondegenerate.result rule34_nondegenerate.integrals
  refine antiderivRec_open Calc.real _ (TrinomialProofs.explicitPart rule34_nondegenerate.result) (rule34_nondegenerate.integrals.head!.2)
    (TrinomialProofs.coefficient rule34_nondegenerate.result) (by decide) (by decide) (by decide) ?_
  intro env hcs t hF
  rcases hm : Interp.real.toInt? (env "m") with _ | m
  · have h := hF.self_of_nhds
    simp [rule34_nondegenerate, Defined, eval, hm] at h
  have em := (Interp.real.toInt?_eq _ _).mp hm
  rcases hn : Interp.real.toInt? (env "n") with _ | n
  · have h := hF.self_of_nhds
    simp [rule34_nondegenerate, Defined, eval, hn] at h
  have en := (Interp.real.toInt?_eq _ _).mp hn
  rcases hp : Interp.real.toInt? (env "p") with _ | p
  · have h := hF.self_of_nhds
    simp [rule34_nondegenerate, Defined, eval, hp] at h
  have ep := (Interp.real.toInt?_eq _ _).mp hp
  have hrel := hcs (.eq (.var "n2") (.app2 .mul (.int 2) (.var "n"))) (by simp [rule34_nondegenerate])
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
  have hx4 : Interp.real.toInt? ((env "p" + (1)) + (-1)) = some (p) :=
    (Interp.real.toInt?_eq _ _).mpr (by simp only [ep]; exponentCast)
  have hx5 : Interp.real.toInt? (((2) * env "n") + (-1)) = some (2*n - 1) :=
    (Interp.real.toInt?_eq _ _).mpr (by simp only [en]; exponentCast)
  have hx6 : Interp.real.toInt? (env "n" + (-1)) = some (n - 1) :=
    (Interp.real.toInt?_eq _ _).mpr (by simp only [en]; exponentCast)
  have guard1 := hcs (.gt (.var "n") (.int 0)) (by simp [rule34_nondegenerate])
  simp [Cond.Holds, Defined, eval, Interp.real, en] at guard1
  have bound1 : (0) < n := by exact_mod_cast guard1
  have guard2 := hcs (.gt (.int (-1)) (.var "p")) (by simp [rule34_nondegenerate])
  simp [Cond.Holds, Defined, eval, Interp.real, ep] at guard2
  have bound2 : p < (-1) := by exact_mod_cast guard2
  have guard4 := hcs (.ne (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "a")) (.var "f")) (.var "n")) (.app2 .add (.var "p") (.int 1))) (.int 0)) (by simp [rule34_nondegenerate])
  simp [Cond.Holds, Defined, eval] at guard4
  have hdom := hF.self_of_nhds
  trinomialSimp [rule34_nondegenerate, Defined, eval, hm, hn, hp, hn2, hx0, hx1, hx2, hx3, hx4, hx5, hx6, Toolkit.real_zpow_two_mul] at hdom
  have htime : (n < 0 → t ≠ 0) := by clear * - hdom; tauto
  have htimeOk : t ≠ 0 ∨ 0 ≤ n := by by_cases h : n < 0; exact Or.inl (htime h); exact Or.inr (by omega)
  have hpoly : p < 0 → (env "a" + env "c"*(t^n)^2) ≠ 0 := by clear * - hdom; tauto
  have hpolyOk : (env "a" + env "c"*(t^n)^2) ≠ 0 ∨ 0 ≤ p := by by_cases h : p < 0; exact Or.inl (hpoly h); exact Or.inr (by omega)
  have hscale : m < 0 → env "f" ≠ 0 ∧ t ≠ 0 := by clear * - hdom; tauto
  have hscaleOk : env "f"*t ≠ 0 ∨ 0 ≤ m := by
    by_cases h : m < 0
    · exact Or.inl (mul_ne_zero (hscale h).1 (hscale h).2)
    · exact Or.inr (by omega)
  have htDouble : 2*n < 0 → t ≠ 0 := fun _ => htime (by omega)
  have hnextQ : p+1 < 0 → (env "a" + env "c"*(t^n)^2) ≠ 0 := fun _ => hpoly (by omega)
  have hnextQOk : (env "a" + env "c"*(t^n)^2) ≠ 0 ∨ 0 ≤ p+1 := hpolyOk.imp_right (by omega)
  have htDoubleOk : t ≠ 0 ∨ 0 ≤ 2*n := htimeOk.imp_right (by omega)
  have hscaleSplit : (env "f" ≠ 0 ∧ t ≠ 0) ∨ 0 ≤ m := hscaleOk.imp_left mul_ne_zero_iff.mp
  have hnextX : m+1 < 0 → env "f" ≠ 0 ∧ t ≠ 0 := fun _ => hscale (by omega)
  have hnextXOk : (env "f" ≠ 0 ∧ t ≠ 0) ∨ 0 ≤ m+1 := hscaleSplit.imp_right (by omega)
  clear hF hcs
  repeat' casesm* _ ∧ _
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · trinomialSimp [rule34_nondegenerate, Defined, TrinomialProofs.explicitPart, TrinomialProofs.coefficient, eval, Expr.varList, hm, hn, hp, hn2, hx0, hx1, hx2, hx3, hx4, hx5, hx6, Toolkit.real_zpow_two_mul]
    all_goals repeat' apply And.intro
    all_goals domainConjunct
  · trinomialSimp [rule34_nondegenerate, Ok, TrinomialProofs.explicitPart, TrinomialProofs.coefficient, eval, Expr.varList, hm, hn, hp, hn2, hx0, hx1, hx2, hx3, hx4, hx5, hx6, Toolkit.real_zpow_two_mul]
    all_goals repeat' apply And.intro
    all_goals domainConjunct
  · trinomialSimp [rule34_nondegenerate, Defined, TrinomialProofs.explicitPart, TrinomialProofs.coefficient, eval, Expr.varList, hm, hn, hp, hn2, hx0, hx1, hx2, hx3, hx4, hx5, hx6, Toolkit.real_zpow_two_mul]
    all_goals repeat' apply And.intro
    all_goals domainConjunct
  · trinomialSimp [rule34_nondegenerate, Ok, TrinomialProofs.explicitPart, TrinomialProofs.coefficient, eval, Expr.varList, hm, hn, hp, hn2, hx0, hx1, hx2, hx3, hx4, hx5, hx6, Toolkit.real_zpow_two_mul]
    all_goals repeat' apply And.intro
    all_goals domainConjunct
  · trinomialSimp [rule34_nondegenerate, Defined, TrinomialProofs.explicitPart, TrinomialProofs.coefficient, eval, Expr.varList, hm, hn, hp, hn2, hx0, hx1, hx2, hx3, hx4, hx5, hx6, Toolkit.real_zpow_two_mul]
    all_goals repeat' apply And.intro
    all_goals domainConjunct
  · trinomialSimp [rule34_nondegenerate, TrinomialProofs.explicitPart, TrinomialProofs.coefficient, eval, d, hm, hn, hp, hn2, hx0, hx1, hx2, hx3, hx4, hx5, hx6, Toolkit.real_zpow_two_mul]
    rw [Toolkit.real_zpow_succ_of _ m hscaleOk]
    rw [Toolkit.real_zpow_succ_of _ p hpolyOk]
    rw [TrinomialProofs.doublePred]
    generalize (env "f"*t)^m = M
    generalize (env "a" + env "c"*(t^n)^2)^p = P
    have hnonzero : n ≠ 0 := by nonzeroExponent
    rw [← Toolkit.real_zpow_add_neg_one_mul _ n hnonzero htime]
    field_simp
    ring_nf

end

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.IntegrationNum1.Helpers (migrated)

/-- integration.rubi_1_2_3_4_r37 with non-degeneracy conditions (numerically checked) -/
def rule35_nondegenerate : CRule where
  id := "integration.rubi_1_2_3_4_r37_nondegenerate"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.4 (f x)^m (d+e x^n)^q (a+b x^n+c x^(2 n))^p:37"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m")) (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.var "n"))))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .mul (.var "c") (.pow (.var "x") (.var "n2")))) (.var "p")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "e") (.pow (.var "f") (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1))))) (.pow (.app2 .mul (.var "f") (.var "x")) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.var "n"))) (.int 1)))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .mul (.var "c") (.pow (.var "x") (.app2 .mul (.int 2) (.var "n"))))) (.app2 .add (.var "p") (.int 1)))) (.pow (.app2 .mul (.var "c") (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.var "n") (.app2 .add (.app2 .mul (.int 2) (.var "p")) (.int 1)))) (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "f") (.var "n"))) (.pow (.app2 .mul (.var "c") (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.var "n") (.app2 .add (.app2 .mul (.int 2) (.var "p")) (.int 1)))) (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.var "n")))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .mul (.var "c") (.pow (.var "x") (.app2 .mul (.int 2) (.var "n"))))) (.var "p"))) (.app2 .add (.app2 .mul (.app2 .mul (.var "a") (.var "e")) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.var "n"))) (.int 1))) (.app2 .mul (.app2 .add (.app2 .mul (.app2 .mul (.var "b") (.var "e")) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.var "n") (.var "p"))) (.int 1))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "d")) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.var "n") (.app2 .add (.app2 .mul (.int 2) (.var "p")) (.int 1)))) (.int 1)))) (.pow (.var "x") (.var "n"))))))]
  independent := ["a", "b", "c", "d", "e", "f", "p", "m", "n", "n2"]
  conditions := [.eq (.var "n2") (.app2 .mul (.int 2) (.var "n")),
    .ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0),
    .int (.var "n"),
    .gt (.var "n") (.int 0),
    .gt (.var "m") (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1))),
    .ne (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.var "n") (.app2 .add (.app2 .mul (.int 2) (.var "p")) (.int 1)))) (.int 1)) (.int 0),
    .int (.var "p"),
    .ne (.app2 .mul (.var "c") (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.var "n") (.app2 .add (.app2 .mul (.int 2) (.var "p")) (.int 1)))) (.int 1))) (.int 0)]
  priority := 12133
  description := "RUBI 1.2.3.4 #37"
  provenance := migrated "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.4 (f x)^m (d+e x^n)^q (a+b x^n+c x^(2 n))^p:37" "1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.4 (f x)^m (d+e x^n)^q (a+b x^n+c x^(2 n))^p.m#37"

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
theorem rule35_nondegenerate_real : rule35_nondegenerate.Holds .real := by
  show AntiderivRecHolds Interp.real "x" rule35_nondegenerate.conditions rule35_nondegenerate.body rule35_nondegenerate.result rule35_nondegenerate.integrals
  refine antiderivRec_open Calc.real _ (TrinomialProofs.explicitPart rule35_nondegenerate.result) (rule35_nondegenerate.integrals.head!.2)
    (TrinomialProofs.coefficient rule35_nondegenerate.result) (by decide) (by decide) (by decide) ?_
  intro env hcs t hF
  rcases hm : Interp.real.toInt? (env "m") with _ | m
  · have h := hF.self_of_nhds
    simp [rule35_nondegenerate, Defined, eval, hm] at h
  have em := (Interp.real.toInt?_eq _ _).mp hm
  rcases hn : Interp.real.toInt? (env "n") with _ | n
  · have h := hF.self_of_nhds
    simp [rule35_nondegenerate, Defined, eval, hn] at h
  have en := (Interp.real.toInt?_eq _ _).mp hn
  rcases hp : Interp.real.toInt? (env "p") with _ | p
  · have h := hF.self_of_nhds
    simp [rule35_nondegenerate, Defined, eval, hp] at h
  have ep := (Interp.real.toInt?_eq _ _).mp hp
  have hrel := hcs (.eq (.var "n2") (.app2 .mul (.int 2) (.var "n"))) (by simp [rule35_nondegenerate])
  simp [Cond.Holds, Defined, eval] at hrel
  have hn2 : Interp.real.toInt? (env "n2") = some (2*n) :=
    (Interp.real.toInt?_eq _ _).mpr (by rw [hrel,en]; exponentCast)
  have hx0 : Interp.real.toInt? (env "m" + ((-1) * env "n")) = some (m - n) :=
    (Interp.real.toInt?_eq _ _).mpr (by simp only [em, en]; exponentCast)
  have hx1 : Interp.real.toInt? ((2) * env "n") = some (2*n) :=
    (Interp.real.toInt?_eq _ _).mpr (by simp only [en]; exponentCast)
  have hx2 : Interp.real.toInt? (env "n" + -1) = some (n - 1) :=
    (Interp.real.toInt?_eq _ _).mpr (by simp only [en]; exponentCast)
  have hx3 : Interp.real.toInt? ((env "n" + -1) + (-1)) = some (n - 2) :=
    (Interp.real.toInt?_eq _ _).mpr (by simp only [en]; exponentCast)
  have hx4 : Interp.real.toInt? ((env "m" + ((-1) * env "n")) + (1)) = some (m - n + 1) :=
    (Interp.real.toInt?_eq _ _).mpr (by simp only [em, en]; exponentCast)
  have hx5 : Interp.real.toInt? (((env "m" + ((-1) * env "n")) + (1)) + (-1)) = some (m - n) :=
    (Interp.real.toInt?_eq _ _).mpr (by simp only [em, en]; exponentCast)
  have hx6 : Interp.real.toInt? (env "p" + (1)) = some (p + 1) :=
    (Interp.real.toInt?_eq _ _).mpr (by simp only [ep]; exponentCast)
  have hx7 : Interp.real.toInt? ((env "p" + (1)) + (-1)) = some (p) :=
    (Interp.real.toInt?_eq _ _).mpr (by simp only [ep]; exponentCast)
  have hx8 : Interp.real.toInt? (env "n" + (-1)) = some (n - 1) :=
    (Interp.real.toInt?_eq _ _).mpr (by simp only [en]; exponentCast)
  have hx9 : Interp.real.toInt? (((2) * env "n") + (-1)) = some (2*n - 1) :=
    (Interp.real.toInt?_eq _ _).mpr (by simp only [en]; exponentCast)
  simp only [neg_one_mul] at hx0 hx4 hx5
  have guard0 := hcs (.ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0)) (by simp [rule35_nondegenerate])
  simp [Cond.Holds, Defined, eval] at guard0
  have guard2 := hcs (.gt (.var "n") (.int 0)) (by simp [rule35_nondegenerate])
  simp [Cond.Holds, Defined, eval, Interp.real, en] at guard2
  have bound2 : (0) < n := by exact_mod_cast guard2
  have guard3 := hcs (.gt (.var "m") (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1)))) (by simp [rule35_nondegenerate])
  simp [Cond.Holds, Defined, eval, Interp.real, em, en] at guard3
  have bound3 : n < m + 1 := by exact_mod_cast guard3
  have guard4 := hcs (.ne (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.var "n") (.app2 .add (.app2 .mul (.int 2) (.var "p")) (.int 1)))) (.int 1)) (.int 0)) (by simp [rule35_nondegenerate])
  simp [Cond.Holds, Defined, eval] at guard4
  have guard6 := hcs (.ne (.app2 .mul (.var "c") (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.var "n") (.app2 .add (.app2 .mul (.int 2) (.var "p")) (.int 1)))) (.int 1))) (.int 0)) (by simp [rule35_nondegenerate])
  simp [Cond.Holds, Defined, eval] at guard6
  have hdom := hF.self_of_nhds
  trinomialSimp [rule35_nondegenerate, Defined, eval, hm, hn, hp, hn2, hx0, hx1, hx2, hx3, hx4, hx5, hx6, hx7, hx8, hx9, Toolkit.real_zpow_two_mul] at hdom
  have htime : (n < 0 → t ≠ 0) := by clear * - hdom; tauto
  have htimeOk : t ≠ 0 ∨ 0 ≤ n := by by_cases h : n < 0; exact Or.inl (htime h); exact Or.inr (by omega)
  have hpoly : p < 0 → (env "a" + env "b"*t^n + env "c"*(t^n)^2) ≠ 0 := by clear * - hdom; tauto
  have hpolyOk : (env "a" + env "b"*t^n + env "c"*(t^n)^2) ≠ 0 ∨ 0 ≤ p := by by_cases h : p < 0; exact Or.inl (hpoly h); exact Or.inr (by omega)
  have hscale : m < 0 → env "f" ≠ 0 ∧ t ≠ 0 := by clear * - hdom; tauto
  have hscaleOk : env "f"*t ≠ 0 ∨ 0 ≤ m := by
    by_cases h : m < 0
    · exact Or.inl (mul_ne_zero (hscale h).1 (hscale h).2)
    · exact Or.inr (by omega)
  have htDouble : 2*n < 0 → t ≠ 0 := fun _ => htime (by omega)
  have hnextQ : p+1 < 0 → (env "a" + env "b"*t^n + env "c"*(t^n)^2) ≠ 0 := fun _ => hpoly (by omega)
  have hnextQOk : (env "a" + env "b"*t^n + env "c"*(t^n)^2) ≠ 0 ∨ 0 ≤ p+1 := hpolyOk.imp_right (by omega)
  have htDoubleOk : t ≠ 0 ∨ 0 ≤ 2*n := htimeOk.imp_right (by omega)
  have hscaleSplit : (env "f" ≠ 0 ∧ t ≠ 0) ∨ 0 ≤ m := hscaleOk.imp_left mul_ne_zero_iff.mp
  have hnextX : m+1 < 0 → env "f" ≠ 0 ∧ t ≠ 0 := fun _ => hscale (by omega)
  have hnextXOk : (env "f" ≠ 0 ∧ t ≠ 0) ∨ 0 ≤ m+1 := hscaleSplit.imp_right (by omega)
  clear hF hcs
  repeat' casesm* _ ∧ _
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · trinomialSimp [rule35_nondegenerate, Defined, TrinomialProofs.explicitPart, TrinomialProofs.coefficient, eval, Expr.varList, hm, hn, hp, hn2, hx0, hx1, hx2, hx3, hx4, hx5, hx6, hx7, hx8, hx9, Toolkit.real_zpow_two_mul]
    all_goals repeat' apply And.intro
    all_goals domainConjunct
  · trinomialSimp [rule35_nondegenerate, Ok, TrinomialProofs.explicitPart, TrinomialProofs.coefficient, eval, Expr.varList, hm, hn, hp, hn2, hx0, hx1, hx2, hx3, hx4, hx5, hx6, hx7, hx8, hx9, Toolkit.real_zpow_two_mul]
    all_goals repeat' apply And.intro
    all_goals domainConjunct
  · trinomialSimp [rule35_nondegenerate, Defined, TrinomialProofs.explicitPart, TrinomialProofs.coefficient, eval, Expr.varList, hm, hn, hp, hn2, hx0, hx1, hx2, hx3, hx4, hx5, hx6, hx7, hx8, hx9, Toolkit.real_zpow_two_mul]
    all_goals repeat' apply And.intro
    all_goals domainConjunct
  · trinomialSimp [rule35_nondegenerate, Ok, TrinomialProofs.explicitPart, TrinomialProofs.coefficient, eval, Expr.varList, hm, hn, hp, hn2, hx0, hx1, hx2, hx3, hx4, hx5, hx6, hx7, hx8, hx9, Toolkit.real_zpow_two_mul]
    all_goals repeat' apply And.intro
    all_goals domainConjunct
  · trinomialSimp [rule35_nondegenerate, Defined, TrinomialProofs.explicitPart, TrinomialProofs.coefficient, eval, Expr.varList, hm, hn, hp, hn2, hx0, hx1, hx2, hx3, hx4, hx5, hx6, hx7, hx8, hx9, Toolkit.real_zpow_two_mul]
    all_goals repeat' apply And.intro
    all_goals domainConjunct
  · trinomialSimp [rule35_nondegenerate, TrinomialProofs.explicitPart, TrinomialProofs.coefficient, eval, d, hm, hn, hp, hn2, hx0, hx1, hx2, hx3, hx4, hx5, hx6, hx7, hx8, hx9, Toolkit.real_zpow_two_mul]
    rw [Toolkit.real_zpow_succ_of _ p hpolyOk]
    rw [TrinomialProofs.doublePred]
    have hshift : (env "f"*t)^m = (env "f"*t)^(m-n) * (env "f"*t)^n := by
      conv_lhs => rw [show m = (m-n)+n by omega]
      exact zpow_add' (Or.inr (Or.inl (by omega)))
    rw [hshift, mul_zpow (env "f") t n, Toolkit.real_zpow_succ_of _ (m-n) (Or.inr (by omega))]
    have hn0 : n ≠ 0 := by omega
    rw [← Toolkit.real_zpow_add_neg_one_mul (env "f") n hn0 (by intro h; omega)]
    generalize (env "f"*t)^(m-n) = M
    generalize (env "a" + env "b"*t^n + env "c"*(t^n)^2)^p = P
    have hnonzero : n ≠ 0 := by nonzeroExponent
    rw [← Toolkit.real_zpow_add_neg_one_mul _ n hnonzero htime]
    have hDen : env "m" + env "n"*(2*env "p"+1)+1 ≠ 0 := by assumption
    field_simp
    ring_nf at hDen ⊢
    field_simp (disch := first | assumption | (intro h; apply hDen; linear_combination h))
    ring1

end

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.IntegrationNum1.Helpers (migrated)

/-- integration.rubi_1_2_3_4_r39 with non-degeneracy conditions (numerically checked) -/
def rule37_nondegenerate : CRule where
  id := "integration.rubi_1_2_3_4_r39_nondegenerate"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.4 (f x)^m (d+e x^n)^q (a+b x^n+c x^(2 n))^p:39"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m")) (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.var "n"))))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .mul (.var "c") (.pow (.var "x") (.var "n2")))) (.var "p")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.var "d") (.pow (.app2 .mul (.var "f") (.var "x")) (.app2 .add (.var "m") (.int 1)))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .mul (.var "c") (.pow (.var "x") (.app2 .mul (.int 2) (.var "n"))))) (.app2 .add (.var "p") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.var "a") (.var "f")) (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .mul (.var "a") (.pow (.var "f") (.var "n"))) (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.app2 .add (.var "m") (.var "n"))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .mul (.var "c") (.pow (.var "x") (.app2 .mul (.int 2) (.var "n"))))) (.var "p"))) (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.var "a") (.var "e")) (.app2 .add (.var "m") (.int 1))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.var "n") (.app2 .add (.var "p") (.int 1)))) (.int 1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "d")) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.app2 .mul (.int 2) (.var "n")) (.app2 .add (.var "p") (.int 1)))) (.int 1))) (.pow (.var "x") (.var "n"))))))]
  independent := ["a", "b", "c", "d", "e", "f", "p", "m", "n", "n2"]
  conditions := [.eq (.var "n2") (.app2 .mul (.int 2) (.var "n")),
    .ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0),
    .int (.var "n"),
    .gt (.var "n") (.int 0),
    .gt (.int (-1)) (.var "m"),
    .int (.var "p"),
    .ne (.app2 .mul (.app2 .mul (.var "a") (.var "f")) (.app2 .add (.var "m") (.int 1))) (.int 0)]
  priority := 12148
  description := "RUBI 1.2.3.4 #39"
  provenance := migrated "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.4 (f x)^m (d+e x^n)^q (a+b x^n+c x^(2 n))^p:39" "1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.4 (f x)^m (d+e x^n)^q (a+b x^n+c x^(2 n))^p.m#39"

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
theorem rule37_nondegenerate_real : rule37_nondegenerate.Holds .real := by
  show AntiderivRecHolds Interp.real "x" rule37_nondegenerate.conditions rule37_nondegenerate.body rule37_nondegenerate.result rule37_nondegenerate.integrals
  refine antiderivRec_open Calc.real _ (TrinomialProofs.explicitPart rule37_nondegenerate.result) (rule37_nondegenerate.integrals.head!.2)
    (TrinomialProofs.coefficient rule37_nondegenerate.result) (by decide) (by decide) (by decide) ?_
  intro env hcs t hF
  rcases hm : Interp.real.toInt? (env "m") with _ | m
  · have h := hF.self_of_nhds
    simp [rule37_nondegenerate, Defined, eval, hm] at h
  have em := (Interp.real.toInt?_eq _ _).mp hm
  rcases hn : Interp.real.toInt? (env "n") with _ | n
  · have h := hF.self_of_nhds
    simp [rule37_nondegenerate, Defined, eval, hn] at h
  have en := (Interp.real.toInt?_eq _ _).mp hn
  rcases hp : Interp.real.toInt? (env "p") with _ | p
  · have h := hF.self_of_nhds
    simp [rule37_nondegenerate, Defined, eval, hp] at h
  have ep := (Interp.real.toInt?_eq _ _).mp hp
  have hrel := hcs (.eq (.var "n2") (.app2 .mul (.int 2) (.var "n"))) (by simp [rule37_nondegenerate])
  simp [Cond.Holds, Defined, eval] at hrel
  have hn2 : Interp.real.toInt? (env "n2") = some (2*n) :=
    (Interp.real.toInt?_eq _ _).mpr (by rw [hrel,en]; exponentCast)
  have hx0 : Interp.real.toInt? (env "m" + env "n") = some (m + n) :=
    (Interp.real.toInt?_eq _ _).mpr (by simp only [em, en]; exponentCast)
  have hx1 : Interp.real.toInt? ((2) * env "n") = some (2*n) :=
    (Interp.real.toInt?_eq _ _).mpr (by simp only [en]; exponentCast)
  have hx2 : Interp.real.toInt? (env "m" + (1)) = some (m + 1) :=
    (Interp.real.toInt?_eq _ _).mpr (by simp only [em]; exponentCast)
  have hx3 : Interp.real.toInt? ((env "m" + (1)) + (-1)) = some (m) :=
    (Interp.real.toInt?_eq _ _).mpr (by simp only [em]; exponentCast)
  have hx4 : Interp.real.toInt? (env "p" + (1)) = some (p + 1) :=
    (Interp.real.toInt?_eq _ _).mpr (by simp only [ep]; exponentCast)
  have hx5 : Interp.real.toInt? ((env "p" + (1)) + (-1)) = some (p) :=
    (Interp.real.toInt?_eq _ _).mpr (by simp only [ep]; exponentCast)
  have hx6 : Interp.real.toInt? (env "n" + (-1)) = some (n - 1) :=
    (Interp.real.toInt?_eq _ _).mpr (by simp only [en]; exponentCast)
  have hx7 : Interp.real.toInt? (((2) * env "n") + (-1)) = some (2*n - 1) :=
    (Interp.real.toInt?_eq _ _).mpr (by simp only [en]; exponentCast)
  have guard2 := hcs (.gt (.var "n") (.int 0)) (by simp [rule37_nondegenerate])
  simp [Cond.Holds, Defined, eval, Interp.real, en] at guard2
  have bound2 : (0) < n := by exact_mod_cast guard2
  have guard3 := hcs (.gt (.int (-1)) (.var "m")) (by simp [rule37_nondegenerate])
  simp [Cond.Holds, Defined, eval, Interp.real, em] at guard3
  have bound3 : m < (-1) := by exact_mod_cast guard3
  have guard5 := hcs (.ne (.app2 .mul (.app2 .mul (.var "a") (.var "f")) (.app2 .add (.var "m") (.int 1))) (.int 0)) (by simp [rule37_nondegenerate])
  simp [Cond.Holds, Defined, eval] at guard5
  have hdom := hF.self_of_nhds
  trinomialSimp [rule37_nondegenerate, Defined, eval, hm, hn, hp, hn2, hx0, hx1, hx2, hx3, hx4, hx5, hx6, hx7, Toolkit.real_zpow_two_mul] at hdom
  have htime : (n < 0 → t ≠ 0) := by clear * - hdom; tauto
  have htimeOk : t ≠ 0 ∨ 0 ≤ n := by by_cases h : n < 0; exact Or.inl (htime h); exact Or.inr (by omega)
  have hpoly : p < 0 → (env "a" + env "b"*t^n + env "c"*(t^n)^2) ≠ 0 := by clear * - hdom; tauto
  have hpolyOk : (env "a" + env "b"*t^n + env "c"*(t^n)^2) ≠ 0 ∨ 0 ≤ p := by by_cases h : p < 0; exact Or.inl (hpoly h); exact Or.inr (by omega)
  have hscale : m < 0 → env "f" ≠ 0 ∧ t ≠ 0 := by clear * - hdom; tauto
  have hscaleOk : env "f"*t ≠ 0 ∨ 0 ≤ m := by
    by_cases h : m < 0
    · exact Or.inl (mul_ne_zero (hscale h).1 (hscale h).2)
    · exact Or.inr (by omega)
  have htDouble : 2*n < 0 → t ≠ 0 := fun _ => htime (by omega)
  have hnextQ : p+1 < 0 → (env "a" + env "b"*t^n + env "c"*(t^n)^2) ≠ 0 := fun _ => hpoly (by omega)
  have hnextQOk : (env "a" + env "b"*t^n + env "c"*(t^n)^2) ≠ 0 ∨ 0 ≤ p+1 := hpolyOk.imp_right (by omega)
  have htDoubleOk : t ≠ 0 ∨ 0 ≤ 2*n := htimeOk.imp_right (by omega)
  have hscaleSplit : (env "f" ≠ 0 ∧ t ≠ 0) ∨ 0 ≤ m := hscaleOk.imp_left mul_ne_zero_iff.mp
  have hnextX : m+1 < 0 → env "f" ≠ 0 ∧ t ≠ 0 := fun _ => hscale (by omega)
  have hnextXOk : (env "f" ≠ 0 ∧ t ≠ 0) ∨ 0 ≤ m+1 := hscaleSplit.imp_right (by omega)
  obtain ⟨hf,ht⟩ := hscale (by omega)
  have hfn := zpow_ne_zero n hf
  clear hF hcs
  repeat' casesm* _ ∧ _
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · trinomialSimp [rule37_nondegenerate, Defined, TrinomialProofs.explicitPart, TrinomialProofs.coefficient, eval, Expr.varList, hm, hn, hp, hn2, hx0, hx1, hx2, hx3, hx4, hx5, hx6, hx7, Toolkit.real_zpow_two_mul, hf, ht, hfn]
    all_goals repeat' apply And.intro
    all_goals domainConjunct
  · trinomialSimp [rule37_nondegenerate, Ok, TrinomialProofs.explicitPart, TrinomialProofs.coefficient, eval, Expr.varList, hm, hn, hp, hn2, hx0, hx1, hx2, hx3, hx4, hx5, hx6, hx7, Toolkit.real_zpow_two_mul, hf, ht, hfn]
    all_goals repeat' apply And.intro
    all_goals domainConjunct
  · trinomialSimp [rule37_nondegenerate, Defined, TrinomialProofs.explicitPart, TrinomialProofs.coefficient, eval, Expr.varList, hm, hn, hp, hn2, hx0, hx1, hx2, hx3, hx4, hx5, hx6, hx7, Toolkit.real_zpow_two_mul, hf, ht, hfn]
    all_goals repeat' apply And.intro
    all_goals domainConjunct
  · trinomialSimp [rule37_nondegenerate, Ok, TrinomialProofs.explicitPart, TrinomialProofs.coefficient, eval, Expr.varList, hm, hn, hp, hn2, hx0, hx1, hx2, hx3, hx4, hx5, hx6, hx7, Toolkit.real_zpow_two_mul, hf, ht, hfn]
    all_goals domainConjunct
  · trinomialSimp [rule37_nondegenerate, Defined, TrinomialProofs.explicitPart, TrinomialProofs.coefficient, eval, Expr.varList, hm, hn, hp, hn2, hx0, hx1, hx2, hx3, hx4, hx5, hx6, hx7, Toolkit.real_zpow_two_mul, hf, ht, hfn]
    all_goals domainConjunct
  · trinomialSimp [rule37_nondegenerate, TrinomialProofs.explicitPart, TrinomialProofs.coefficient, eval, d, hm, hn, hp, hn2, hx0, hx1, hx2, hx3, hx4, hx5, hx6, hx7, Toolkit.real_zpow_two_mul, hf, ht, hfn]
    rw [Toolkit.real_zpow_succ_of _ m hscaleOk]
    rw [Toolkit.real_zpow_succ_of _ p hpolyOk]
    rw [TrinomialProofs.doublePred]
    rw [zpow_add₀ (mul_ne_zero hf ht) m n, mul_zpow (env "f") t n]
    generalize (env "f"*t)^m = M
    generalize (env "a" + env "b"*t^n + env "c"*(t^n)^2)^p = P
    have hnonzero : n ≠ 0 := by nonzeroExponent
    rw [← Toolkit.real_zpow_add_neg_one_mul _ n hnonzero htime]
    field_simp [hfn]
    ring_nf

end

section
open OSR OSR.Calculus OSR.SymDeriv Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜}

set_option maxHeartbeats 600000 in
theorem split_holds (C : Calc I) (cs : List Cond) :
    AntiderivRecHolds I "x" cs rule33_weight.body rule33_weight.result rule33_weight.integrals := by
  refine antiderivRec_lin2 C _ (Toolkit.Statements.trinomialWeight_weight (.var "m")) (Toolkit.Statements.trinomialWeight_weight Toolkit.Statements.total)
    (Toolkit.Statements.trinomialWeight_coeff "d") (Toolkit.Statements.trinomialWeight_coeff "e") (by decide) (by decide) ?_
  intro env _ t hF
  have h := hF.self_of_nhds
  rcases hm : I.toInt? (env "m") with _ | m
  · simp [rule33_weight, Toolkit.Statements.trinomial, Toolkit.Statements.xn, Defined, eval, hm] at h
  rcases hn : I.toInt? (env "n") with _ | n
  · simp [rule33_weight, Toolkit.Statements.trinomial, Toolkit.Statements.xn, Defined, eval, hn] at h
  rcases hn2 : I.toInt? (env "n2") with _ | n2
  · simp [rule33_weight, Toolkit.Statements.trinomial, Toolkit.Statements.xn, Defined, eval, hn2] at h
  rcases hp : I.toInt? (env "p") with _ | p
  · simp [rule33_weight, Toolkit.Statements.trinomial, Toolkit.Statements.xn, Defined, eval, hp] at h
  have sum : I.toInt? (env "m" + env "n") = some (m+n) :=
    (I.toInt?_eq _ _).mpr (by rw [(I.toInt?_eq _ _).mp hm, (I.toInt?_eq _ _).mp hn]; simp)
  norm_num [rule33_weight, Toolkit.Statements.trinomial, Toolkit.Statements.xn, Defined, eval, hm, hn, hn2, hp] at h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals norm_num [rule33_weight, Toolkit.Statements.trinomial, Toolkit.Statements.xn, Toolkit.Statements.trinomialWeight_coeff, Toolkit.Statements.trinomialWeight_weight, Toolkit.Statements.total, Defined, Ok, eval, Expr.varList,
    hm, hn, hn2, hp, sum]
  all_goals try solve | grind -ring
  rw [Toolkit.zpow_add_of_defined _ m n (by grind) (by grind), mul_zpow]
  ring

theorem rule33_weight_real : rule33_weight.Holds .real :=
  split_holds Calc.real rule33_weight.conditions

theorem rule33_weight_complex : rule33_weight.Holds .complex :=
  split_holds Calc.complex rule33_weight.conditions

theorem rule37_weight_real : rule37_weight.Holds .real :=
  split_holds Calc.real rule37_weight.conditions

theorem rule37_weight_complex : rule37_weight.Holds .complex :=
  split_holds Calc.complex rule37_weight.conditions

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

def Helpers.integrationRec103_migrated (legacy rubi : String) : Provenance :=
  { method := .derived,
    sources := [
      { name := Toolkit.Helpers.integrationRec103_repo, locator := legacy, revision := some Toolkit.Helpers.integrationRec103_rev, license := some "MIT" },
      { name := "Rubi", locator := rubi, revision := some "4.16.1", license := some "MIT" }] }

/-- rubi_1_2_3_4_r40 with the non-degeneracy conditions of its result -/
def rule38_nondegenerate : CRule where
  id := "integration.rubi_1_2_3_4_r40_nondegenerate"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.4 (f x)^m (d+e x^n)^q (a+b x^n+c x^(2 n))^p:40"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m")) (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.var "n"))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.var "n2")))) (.var "p")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.var "d") (.pow (.app2 .mul (.var "f") (.var "x")) (.app2 .add (.var "m") (.int 1)))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.app2 .mul (.int 2) (.var "n"))))) (.app2 .add (.var "p") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.var "a") (.var "f")) (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .mul (.var "a") (.pow (.var "f") (.var "n"))) (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", .app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.app2 .add (.var "m") (.var "n"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.app2 .mul (.int 2) (.var "n"))))) (.var "p"))) (.app2 .add (.app2 .mul (.app2 .mul (.var "a") (.var "e")) (.app2 .add (.var "m") (.int 1))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "d")) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.app2 .mul (.int 2) (.var "n")) (.app2 .add (.var "p") (.int 1)))) (.int 1))) (.pow (.var "x") (.var "n")))))]
  independent := ["a", "c", "d", "e", "f", "p", "m", "n", "n2"]
  conditions := [.eq (.var "n2") (.app2 .mul (.int 2) (.var "n")), .int (.var "n"), .gt (.var "n") (.int 0), .gt (.int (-1)) (.var "m"), .int (.var "p"),
    .ne (.app2 .mul (.app2 .mul (.var "a") (.var "f")) (.app2 .add (.var "m") (.int 1))) (.int 0),
    .ne (.app2 .mul (.app2 .mul (.var "a") (.pow (.var "f") (.var "n"))) (.app2 .add (.var "m") (.int 1))) (.int 0)]
  priority := 9211
  description := "rubi_1_2_3_4_r40 with the non-degeneracy conditions of its result"
  provenance := Helpers.integrationRec103_migrated "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.4 (f x)^m (d+e x^n)^q (a+b x^n+c x^(2 n))^p:40" "1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.4 (f x)^m (d+e x^n)^q (a+b x^n+c x^(2 n))^p.m#40"

/-- rubi_1_2_3_4_r34 with the non-degeneracy conditions of its result -/
def rule32_nondegenerate : CRule where
  id := "integration.rubi_1_2_3_4_r34_nondegenerate"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.4 (f x)^m (d+e x^n)^q (a+b x^n+c x^(2 n))^p:34"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m")) (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.var "n"))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.var "n2")))) (.var "p")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "f") (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app2 .mul (.var "f") (.var "x")) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.var "n"))) (.int 1)))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.app2 .mul (.int 2) (.var "n"))))) (.app2 .add (.var "p") (.int 1)))) (.app2 .add (.app2 .mul (.var "a") (.var "e")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "d")) (.pow (.var "x") (.var "n"))))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "a")) (.var "c")) (.var "n")) (.app2 .add (.var "p") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.pow (.var "f") (.var "n")) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "a")) (.var "c")) (.var "n")) (.app2 .add (.var "p") (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", .app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.var "n")))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.app2 .mul (.int 2) (.var "n"))))) (.app2 .add (.var "p") (.int 1)))) (.app2 .add (.app2 .mul (.app2 .mul (.var "a") (.var "e")) (.app2 .add (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.var "m"))) (.app2 .mul (.int (-1)) (.int 1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.var "c") (.var "d")) (.app2 .add (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "n")) (.var "p")) (.app2 .mul (.int 2) (.var "n"))) (.var "m")) (.int 1))) (.pow (.var "x") (.var "n")))))]
  independent := ["a", "c", "d", "e", "f", "m", "n", "n2", "p"]
  conditions := [.eq (.var "n2") (.app2 .mul (.int 2) (.var "n")), .int (.var "n"), .gt (.var "n") (.int 0), .gt (.int (-1)) (.var "p"), .gt (.var "m") (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1))), .int (.var "p"),
    .ne (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "a")) (.var "c")) (.var "n")) (.app2 .add (.var "p") (.int 1))) (.int 0)]
  priority := 9212
  description := "rubi_1_2_3_4_r34 with the non-degeneracy conditions of its result"
  provenance := Helpers.integrationRec103_migrated "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.4 (f x)^m (d+e x^n)^q (a+b x^n+c x^(2 n))^p:34" "1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.4 (f x)^m (d+e x^n)^q (a+b x^n+c x^(2 n))^p.m#34"

/-- rubi_1_2_3_4_r38 with the non-degeneracy conditions of its result -/
def rule36_nondegenerate : CRule where
  id := "integration.rubi_1_2_3_4_r38_nondegenerate"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.4 (f x)^m (d+e x^n)^q (a+b x^n+c x^(2 n))^p:38"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m")) (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.var "n"))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.var "n2")))) (.var "p")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "e") (.pow (.var "f") (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1))))) (.pow (.app2 .mul (.var "f") (.var "x")) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.var "n"))) (.int 1)))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.app2 .mul (.int 2) (.var "n"))))) (.app2 .add (.var "p") (.int 1)))) (.pow (.app2 .mul (.var "c") (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.var "n") (.app2 .add (.app2 .mul (.int 2) (.var "p")) (.int 1)))) (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "f") (.var "n"))) (.pow (.app2 .mul (.var "c") (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.var "n") (.app2 .add (.app2 .mul (.int 2) (.var "p")) (.int 1)))) (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", .app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.var "n")))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.app2 .mul (.int 2) (.var "n"))))) (.var "p"))) (.app2 .add (.app2 .mul (.app2 .mul (.var "a") (.var "e")) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.var "n"))) (.int 1))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "d")) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.var "n") (.app2 .add (.app2 .mul (.int 2) (.var "p")) (.int 1)))) (.int 1))) (.pow (.var "x") (.var "n")))))]
  independent := ["a", "c", "d", "e", "f", "p", "m", "n", "n2"]
  conditions := [.eq (.var "n2") (.app2 .mul (.int 2) (.var "n")), .int (.var "n"), .gt (.var "n") (.int 0), .gt (.var "m") (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1))), .ne (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.var "n") (.app2 .add (.app2 .mul (.int 2) (.var "p")) (.int 1)))) (.int 1)) (.int 0), .int (.var "p"),
    .ne (.app2 .mul (.var "c") (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.var "n") (.app2 .add (.app2 .mul (.int 2) (.var "p")) (.int 1)))) (.int 1))) (.int 0)]
  priority := 9213
  description := "rubi_1_2_3_4_r38 with the non-degeneracy conditions of its result"
  provenance := Helpers.integrationRec103_migrated "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.4 (f x)^m (d+e x^n)^q (a+b x^n+c x^(2 n))^p:38" "1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.4 (f x)^m (d+e x^n)^q (a+b x^n+c x^(2 n))^p.m#38"

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

theorem rubi1234r40Nondeg_holds [CharZero 𝕜] (I : Interp 𝕜) (hlt : ∀ q r : ℚ, I.lt (q : 𝕜) (r : 𝕜) ↔ q < r) :
    AntiderivRecHolds I "x" rule38_nondegenerate.conditions rule38_nondegenerate.body rule38_nondegenerate.result rule38_nondegenerate.integrals := by
  intro env hc t hF
  have ord : ∀ (x y : ℤ), I.lt (x : 𝕜) (y : 𝕜) → x < y := by
    intro x y h
    have h' : I.lt ((x : ℚ) : 𝕜) ((y : ℚ) : 𝕜) := by rw [Rat.cast_intCast, Rat.cast_intCast]; exact h
    exact_mod_cast (hlt _ _).1 h'
  have hn2 : env "n2" = 2 * env "n" := by
    have h := hc (.eq (.var "n2") (.app2 .mul (.int 2) (.var "n"))) (by simp [rule38_nondegenerate]); simpa [Cond.Holds, Defined, eval] using h
  have gn := hc (.gt (.var "n") (.int 0)) (by simp [rule38_nondegenerate])
  rcases hk_m : I.toInt? (env "m") with _ | k
  · exfalso; have h := hF.self_of_nhds; simp [rule38_nondegenerate, Defined, eval, hk_m] at h
  rcases hk_n : I.toInt? (env "n") with _ | j
  · exfalso; have h := hF.self_of_nhds; simp [rule38_nondegenerate, Defined, eval, hk_m, hk_n] at h
  rcases hk_p : I.toInt? (env "p") with _ | q
  · exfalso; have h := hF.self_of_nhds; simp [rule38_nondegenerate, Defined, eval, hk_m, hk_n, hk_p] at h
  have h_m : env "m" = (k : 𝕜) := (I.toInt?_eq _ _).1 hk_m
  have h_n : env "n" = (j : 𝕜) := (I.toInt?_eq _ _).1 hk_n
  have h_p : env "p" = (q : 𝕜) := (I.toInt?_eq _ _).1 hk_p
  have hj : 0 < j := by
    simp only [Cond.Holds, Defined, eval, true_and] at gn; rw [h_n] at gn; exact ord _ _ (by simpa using gn)
  have e2 : I.toInt? (env "n2") = some (2 * j) := (I.toInt?_eq _ _).2 (by rw [hn2, h_n]; push_cast; ring)
  have e2' : I.toInt? (2 * env "n") = some (2 * j) := (I.toInt?_eq _ _).2 (by rw [h_n]; push_cast; ring)
  have em1 : I.toInt? (env "m" + 1) = some (k + 1) := (I.toInt?_eq _ _).2 (by rw [h_m]; push_cast; ring)
  have ep1 : I.toInt? (env "p" + 1) = some (q + 1) := (I.toInt?_eq _ _).2 (by rw [h_p]; push_cast; ring)
  have emn : I.toInt? (env "m" + env "n") = some (k + j) := (I.toInt?_eq _ _).2 (by rw [h_m, h_n]; push_cast; ring)
  have emn' : I.toInt? (env "m" + -1 * env "n") = some (k - j) := (I.toInt?_eq _ _).2 (by rw [h_m, h_n]; push_cast; ring)
  have emj : I.toInt? (env "m" + -env "n") = some (k - j) := (I.toInt?_eq _ _).2 (by rw [h_m, h_n]; push_cast; ring)
  have emj' : I.toInt? (env "m" + -1 * env "n" + 1) = some (k - j + 1) := (I.toInt?_eq _ _).2 (by rw [h_m, h_n]; push_cast; ring)
  have emj1 : I.toInt? (env "m" + -env "n" + 1) = some (k - j + 1) := (I.toInt?_eq _ _).2 (by rw [h_m, h_n]; push_cast; ring)
  have emj1' : I.toInt? (env "m" + 1 + -env "n") = some (k - j + 1) := (I.toInt?_eq _ _).2 (by rw [h_m, h_n]; push_cast; ring)
  have ej1 : I.toInt? (env "n" + -1 * 1) = some (j - 1) := (I.toInt?_eq _ _).2 (by rw [h_n]; push_cast; ring)
  have ej1' : I.toInt? (env "n" + -1) = some (j - 1) := (I.toInt?_eq _ _).2 (by rw [h_n]; push_cast; ring)
  have hsq : ∀ w : 𝕜, w ^ (2 * j) = (w ^ j) ^ 2 := by
    intro w; rw [mul_comm, zpow_mul]; norm_cast
  have hj0 : ¬ j < 0 := by omega
  have hj2 : ¬ 2 * j < 0 := by omega
  have hj1 : ¬ j - 1 < 0 := by omega
  have gm := hc (.gt (.int (-1)) (.var "m")) (by simp [rule38_nondegenerate])
  have hk : k < -1 := by
    simp only [Cond.Holds, Defined, eval, true_and] at gm; rw [h_m] at gm; exact ord _ _ (by simpa using gm)
  have hA0 := hc (.ne (.app2 .mul (.app2 .mul (.var "a") (.var "f")) (.app2 .add (.var "m") (.int 1))) (.int 0)) (by simp [rule38_nondegenerate])
  simp [Cond.Holds, Defined, eval] at hA0
  have hA1 := hc (.ne (.app2 .mul (.app2 .mul (.var "a") (.pow (.var "f") (.var "n"))) (.app2 .add (.var "m") (.int 1))) (.int 0)) (by simp [rule38_nondegenerate])
  simp [Cond.Holds, Defined, eval, hk_n] at hA1
  have hBody : ∀ w, Defined I (Function.update env "x" w) rule38_nondegenerate.body → (env "f" * w) ≠ 0 ∧ (q < 0 → (env "a" + env "c" * (w ^ j) ^ 2) ≠ 0) := by
    intro w h
    simp [rule38_nondegenerate, Defined, eval, hk_m, hk_n, hk_p, e2, e2', hsq, em1, ep1, emn, emn', emj, emj', emj1, emj1', ej1, ej1', Toolkit.toInt_neg_one, Toolkit.toInt_two, hj0, hj2] at h
    first | exact ⟨mul_ne_zero (h.1 (by omega)).1 (h.1 (by omega)).2, h.2⟩ | (trace_state; sorry)
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rule38_nondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    obtain ⟨h1, h2⟩ := hBody w hw
    have h1' : env "f" ≠ 0 ∧ w ≠ 0 := ⟨left_ne_zero_of_mul h1, right_ne_zero_of_mul h1⟩
    simp [Defined, eval, hk_m, hk_n, hk_p, e2, e2', hsq, em1, ep1, emn, emn', emj, emj', emj1, emj1', ej1, ej1', Toolkit.toInt_neg_one, Toolkit.toInt_two, hj0, hj2, h1'.1, h1'.2]
    first | exact h2 | done | (trace_state; sorry)
  · filter_upwards [hF] with w hw
    obtain ⟨h1, h2⟩ := hBody w hw
    have h1' : env "f" ≠ 0 ∧ w ≠ 0 := ⟨left_ne_zero_of_mul h1, right_ne_zero_of_mul h1⟩
    simp [rule38_nondegenerate, Defined, eval, recEnv, hk_m, hk_n, hk_p, e2, e2', hsq, em1, ep1, emn, emn', emj, emj', emj1, emj1', ej1, ej1', Toolkit.toInt_neg_one, Toolkit.toInt_two, hj0, hj2, h1'.1, h1'.2, hA0, hA1]
    first | exact fun h => h2 (by omega) | done | (trace_state; sorry)
  · simp only [rule38_nondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    obtain ⟨hE0, hQ0'⟩ := hBody t hF.self_of_nhds
    have hf0 : env "f" ≠ 0 := left_ne_zero_of_mul hE0
    have ht0 : t ≠ 0 := right_ne_zero_of_mul hE0
    have hQq : (env "a" + env "c" * (t ^ j) ^ 2) ≠ 0 ∨ 0 ≤ q := by
      by_cases h : q < 0
      · exact Or.inl (hQ0' h)
      · exact Or.inr (by omega)
    have hQq1 : (env "a" + env "c" * (t ^ j) ^ 2) ≠ 0 ∨ 0 ≤ q + 1 := by
      rcases hQq with h | h
      · exact Or.inl h
      · exact Or.inr (by omega)
    have hΦ' : HasDerivAt (Φ "I1") ((env "f" * t) ^ (k + j) * (env "a" + env "c" * (t ^ j) ^ 2) ^ q * (env "a" * env "e" * (env "m" + 1) + -1 * env "c" * env "d" * (env "m" + 2 * env "n" * (env "p" + 1) + 1) * t ^ j)) t := by
      convert hΦ using 1
      simp [eval, hk_m, hk_n, hk_p, e2, e2', hsq, em1, ep1, emn, emn', emj, emj', emj1, emj1', ej1, ej1', Toolkit.toInt_neg_one, Toolkit.toInt_two]
    have hEF : eval I (Function.update env "x" t) rule38_nondegenerate.body = (env "f" * t) ^ k * (env "d" + env "e" * t ^ j) * (env "a" + env "c" * (t ^ j) ^ 2) ^ q := by
      simp [rule38_nondegenerate, eval, hk_m, hk_n, hk_p, e2, e2', hsq, em1, ep1, emn, emn', emj, emj', emj1, emj1', ej1, ej1', Toolkit.toInt_neg_one, Toolkit.toInt_two]
    have hfun : (fun w => eval I (recEnv env (rule38_nondegenerate.integrals.map (·.1)) Φ "x" w) rule38_nondegenerate.result) =
        fun w => env "d" * (env "f" * w) ^ (k + 1) * (env "a" + env "c" * (w ^ j) ^ 2) ^ (q + 1) * (env "a" * env "f" * (env "m" + 1))⁻¹ +
          1 * (env "a" * env "f" ^ j * (env "m" + 1))⁻¹ * Φ "I1" w := by
      funext w
      simp [rule38_nondegenerate, eval, recEnv, hk_m, hk_n, hk_p, e2, e2', hsq, em1, ep1, emn, emn', emj, emj', emj1, emj1', ej1, ej1', Toolkit.toInt_neg_one, Toolkit.toInt_two, -mul_eq_mul_right_iff, -mul_eq_mul_left_iff]
      try first | ring1 | simp
    rw [hfun, hEF]
    have hY := hasDerivAt_zpow j t (Or.inr (by omega))
    have hQd : HasDerivAt (fun w => (env "a" + env "c" * (w ^ j) ^ 2)) (env "c" * ((2 : ℕ) * (t ^ j) ^ (2 - 1) * ((j : 𝕜) * t ^ (j - 1)))) t :=
      ((hY.pow 2).const_mul (env "c")).const_add (env "a")
    have hEp := HasDerivAt.comp t (hasDerivAt_zpow (k + 1) _ (Or.inl hE0)) ((hasDerivAt_id' t).const_mul (env "f"))
    have hQp := HasDerivAt.comp t (hasDerivAt_zpow (q + 1) _ hQq1) hQd
    refine ((((hEp.const_mul (env "d")).mul hQp).mul_const _).add (hΦ'.const_mul _)).congr_deriv ?_
    simp only [Function.comp_def, add_sub_cancel_right]
    rw [zpow_add_one₀ hE0 k, zpow_add₀ hE0 k j, Toolkit.zpow_add_one_of _ _ hQq]
    generalize (env "f" * t) ^ k = Ek
    generalize (env "a" + env "c" * (t ^ j) ^ 2) ^ q = Qp
    rw [mul_zpow (env "f") t j, show t ^ j = t ^ (j - 1) * t by rw [← Toolkit.zpow_add_one_of _ _ (Or.inr (by omega)), sub_add_cancel]]
    generalize t ^ (j - 1) = T1
    generalize env "f" ^ j = Fj at hA1 ⊢
    simp only [h_m, h_n, h_p] at *
    casesm* _ ∧ _
    field_simp
    push_cast
    ring

theorem rubi1234r34Nondeg_holds [CharZero 𝕜] (I : Interp 𝕜) (hlt : ∀ q r : ℚ, I.lt (q : 𝕜) (r : 𝕜) ↔ q < r) :
    AntiderivRecHolds I "x" rule32_nondegenerate.conditions rule32_nondegenerate.body rule32_nondegenerate.result rule32_nondegenerate.integrals := by
  intro env hc t hF
  have ord : ∀ (x y : ℤ), I.lt (x : 𝕜) (y : 𝕜) → x < y := by
    intro x y h
    have h' : I.lt ((x : ℚ) : 𝕜) ((y : ℚ) : 𝕜) := by rw [Rat.cast_intCast, Rat.cast_intCast]; exact h
    exact_mod_cast (hlt _ _).1 h'
  have hn2 : env "n2" = 2 * env "n" := by
    have h := hc (.eq (.var "n2") (.app2 .mul (.int 2) (.var "n"))) (by simp [rule32_nondegenerate]); simpa [Cond.Holds, Defined, eval] using h
  have gn := hc (.gt (.var "n") (.int 0)) (by simp [rule32_nondegenerate])
  rcases hk_m : I.toInt? (env "m") with _ | k
  · exfalso; have h := hF.self_of_nhds; simp [rule32_nondegenerate, Defined, eval, hk_m] at h
  rcases hk_n : I.toInt? (env "n") with _ | j
  · exfalso; have h := hF.self_of_nhds; simp [rule32_nondegenerate, Defined, eval, hk_m, hk_n] at h
  rcases hk_p : I.toInt? (env "p") with _ | q
  · exfalso; have h := hF.self_of_nhds; simp [rule32_nondegenerate, Defined, eval, hk_m, hk_n, hk_p] at h
  have h_m : env "m" = (k : 𝕜) := (I.toInt?_eq _ _).1 hk_m
  have h_n : env "n" = (j : 𝕜) := (I.toInt?_eq _ _).1 hk_n
  have h_p : env "p" = (q : 𝕜) := (I.toInt?_eq _ _).1 hk_p
  have hj : 0 < j := by
    simp only [Cond.Holds, Defined, eval, true_and] at gn; rw [h_n] at gn; exact ord _ _ (by simpa using gn)
  have e2 : I.toInt? (env "n2") = some (2 * j) := (I.toInt?_eq _ _).2 (by rw [hn2, h_n]; push_cast; ring)
  have e2' : I.toInt? (2 * env "n") = some (2 * j) := (I.toInt?_eq _ _).2 (by rw [h_n]; push_cast; ring)
  have em1 : I.toInt? (env "m" + 1) = some (k + 1) := (I.toInt?_eq _ _).2 (by rw [h_m]; push_cast; ring)
  have ep1 : I.toInt? (env "p" + 1) = some (q + 1) := (I.toInt?_eq _ _).2 (by rw [h_p]; push_cast; ring)
  have emn : I.toInt? (env "m" + env "n") = some (k + j) := (I.toInt?_eq _ _).2 (by rw [h_m, h_n]; push_cast; ring)
  have emn' : I.toInt? (env "m" + -1 * env "n") = some (k - j) := (I.toInt?_eq _ _).2 (by rw [h_m, h_n]; push_cast; ring)
  have emj : I.toInt? (env "m" + -env "n") = some (k - j) := (I.toInt?_eq _ _).2 (by rw [h_m, h_n]; push_cast; ring)
  have emj' : I.toInt? (env "m" + -1 * env "n" + 1) = some (k - j + 1) := (I.toInt?_eq _ _).2 (by rw [h_m, h_n]; push_cast; ring)
  have emj1 : I.toInt? (env "m" + -env "n" + 1) = some (k - j + 1) := (I.toInt?_eq _ _).2 (by rw [h_m, h_n]; push_cast; ring)
  have emj1' : I.toInt? (env "m" + 1 + -env "n") = some (k - j + 1) := (I.toInt?_eq _ _).2 (by rw [h_m, h_n]; push_cast; ring)
  have ej1 : I.toInt? (env "n" + -1 * 1) = some (j - 1) := (I.toInt?_eq _ _).2 (by rw [h_n]; push_cast; ring)
  have ej1' : I.toInt? (env "n" + -1) = some (j - 1) := (I.toInt?_eq _ _).2 (by rw [h_n]; push_cast; ring)
  have hsq : ∀ w : 𝕜, w ^ (2 * j) = (w ^ j) ^ 2 := by
    intro w; rw [mul_comm, zpow_mul]; norm_cast
  have hj0 : ¬ j < 0 := by omega
  have hj2 : ¬ 2 * j < 0 := by omega
  have hj1 : ¬ j - 1 < 0 := by omega
  have gp := hc (.gt (.int (-1)) (.var "p")) (by simp [rule32_nondegenerate])
  have hq : q < -1 := by
    simp only [Cond.Holds, Defined, eval, true_and] at gp; rw [h_p] at gp; exact ord _ _ (by simpa using gp)
  have gm := hc (.gt (.var "m") (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1)))) (by simp [rule32_nondegenerate])
  have hk : j - 1 < k := by
    simp only [Cond.Holds, Defined, eval, true_and] at gm; rw [h_m, h_n] at gm
    exact ord _ _ (by push_cast; simpa [sub_eq_add_neg] using gm)
  have hA0 := hc (.ne (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "a")) (.var "c")) (.var "n")) (.app2 .add (.var "p") (.int 1))) (.int 0)) (by simp [rule32_nondegenerate])
  simp [Cond.Holds, Defined, eval] at hA0
  have hk0 : ¬ k < 0 := by omega
  have hkj : ¬ k - j < 0 := by omega
  have hkj1 : ¬ k - j + 1 < 0 := by omega
  have hBody : ∀ w, Defined I (Function.update env "x" w) rule32_nondegenerate.body → (q < 0 → (env "a" + env "c" * (w ^ j) ^ 2) ≠ 0) := by
    intro w h
    simp [rule32_nondegenerate, Defined, eval, hk_m, hk_n, hk_p, e2, e2', hsq, em1, ep1, emn, emn', emj, emj', emj1, emj1', ej1, ej1', Toolkit.toInt_neg_one, Toolkit.toInt_two, hj0, hj2, hk0] at h
    first | exact h | exact h.2 | (trace_state; sorry)
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rule32_nondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    have h2 := hBody w hw
    simp [Defined, eval, hk_m, hk_n, hk_p, e2, e2', hsq, em1, ep1, emn, emn', emj, emj', emj1, emj1', ej1, ej1', Toolkit.toInt_neg_one, Toolkit.toInt_two, hj0, hj2, hkj]
    first | done | exact h2 | exact fun h => h2 (by omega) | (trace_state; sorry)
  · filter_upwards [hF] with w hw
    have h2 := hBody w hw
    simp [rule32_nondegenerate, Defined, eval, recEnv, hk_m, hk_n, hk_p, e2, e2', hsq, em1, ep1, emn, emn', emj, emj', emj1, emj1', ej1, ej1', Toolkit.toInt_neg_one, Toolkit.toInt_two, hj0, hj2, hj1, hkj1, hA0]
    first | done | exact fun h => h2 (by omega) | (trace_state; sorry)
  · simp only [rule32_nondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hQ0' := hBody t hF.self_of_nhds
    have hQ0 : (env "a" + env "c" * (t ^ j) ^ 2) ≠ 0 := hQ0' (by omega)
    have hΦ' : HasDerivAt (Φ "I1") ((env "f" * t) ^ (k - j) * (env "a" + env "c" * (t ^ j) ^ 2) ^ (q + 1) * (env "a" * env "e" * (env "n" + -1 * env "m" + -1 * 1) + env "c" * env "d" * (2 * env "n" * env "p" + 2 * env "n" + env "m" + 1) * t ^ j)) t := by
      convert hΦ using 1
      simp [eval, hk_m, hk_n, hk_p, e2, e2', hsq, em1, ep1, emn, emn', emj, emj', emj1, emj1', ej1, ej1', Toolkit.toInt_neg_one, Toolkit.toInt_two]
    have hEF : eval I (Function.update env "x" t) rule32_nondegenerate.body = (env "f" * t) ^ k * (env "d" + env "e" * t ^ j) * (env "a" + env "c" * (t ^ j) ^ 2) ^ q := by
      simp [rule32_nondegenerate, eval, hk_m, hk_n, hk_p, e2, e2', hsq, em1, ep1, emn, emn', emj, emj', emj1, emj1', ej1, ej1', Toolkit.toInt_neg_one, Toolkit.toInt_two]
    have hfun : (fun w => eval I (recEnv env (rule32_nondegenerate.integrals.map (·.1)) Φ "x" w) rule32_nondegenerate.result) =
        fun w => env "f" ^ (j - 1) * (env "f" * w) ^ (k - j + 1) * (env "a" + env "c" * (w ^ j) ^ 2) ^ (q + 1) * (env "a" * env "e" + -1 * env "c" * env "d" * w ^ j) * (2 * env "a" * env "c" * env "n" * (env "p" + 1))⁻¹ + env "f" ^ j * (2 * env "a" * env "c" * env "n" * (env "p" + 1))⁻¹ * Φ "I1" w := by
      funext w
      simp [rule32_nondegenerate, eval, recEnv, hk_m, hk_n, hk_p, e2, e2', hsq, em1, ep1, emn, emn', emj, emj', emj1, emj1', ej1, ej1', Toolkit.toInt_neg_one, Toolkit.toInt_two, -mul_eq_mul_right_iff, -mul_eq_mul_left_iff]
      try first | ring1 | simp
    rw [hfun, hEF]
    have hY := hasDerivAt_zpow j t (Or.inr (by omega))
    have hQd : HasDerivAt (fun w => (env "a" + env "c" * (w ^ j) ^ 2)) (env "c" * ((2 : ℕ) * (t ^ j) ^ (2 - 1) * ((j : 𝕜) * t ^ (j - 1)))) t :=
      ((hY.pow 2).const_mul (env "c")).const_add (env "a")
    have hEp := HasDerivAt.comp t (hasDerivAt_zpow (k - j + 1) _ (Or.inr (by omega))) ((hasDerivAt_id' t).const_mul (env "f"))
    have hQp := HasDerivAt.comp t (hasDerivAt_zpow (q + 1) _ (Or.inl hQ0)) hQd
    have hP : HasDerivAt (fun w => env "a" * env "e" + -1 * env "c" * env "d" * w ^ j) (-1 * env "c" * env "d" * ((j : 𝕜) * t ^ (j - 1))) t :=
      (hY.const_mul _).const_add _
    refine (((((hEp.const_mul (env "f" ^ (j - 1))).mul hQp).mul hP).mul_const _).add (hΦ'.const_mul _)).congr_deriv ?_
    simp only [Function.comp_def, Pi.mul_apply, add_sub_cancel_right]
    have za : ∀ (A : 𝕜) (x y : ℤ), 0 ≤ x → 0 ≤ y → A ^ (x + y) = A ^ x * A ^ y := by
      intro A x y hx hy
      lift x to ℕ using hx
      lift y to ℕ using hy
      rw [← Nat.cast_add, zpow_natCast, zpow_natCast, zpow_natCast, pow_add]
    have rk : (env "f" * t) ^ k = (env "f" * t) ^ (k - j) * (env "f" * t) ^ j := by rw [← za _ _ _ (by omega) (by omega)]; congr 1; ring
    have rk1 : (env "f" * t) ^ (k - j + 1) = (env "f" * t) ^ (k - j) * (env "f" * t) := Toolkit.zpow_add_one_of _ _ (Or.inr (by omega))
    have rfj : env "f" ^ j = env "f" ^ (j - 1) * env "f" := by
      rw [← Toolkit.zpow_add_one_of _ _ (Or.inr (by omega)), sub_add_cancel]
    have rtj : t ^ j = t ^ (j - 1) * t := by
      rw [← Toolkit.zpow_add_one_of _ _ (Or.inr (by omega)), sub_add_cancel]
    rw [rk, rk1, zpow_add_one₀ hQ0]
    generalize (env "f" * t) ^ (k - j) = Ek
    generalize (env "a" + env "c" * (t ^ j) ^ 2) ^ q = Qp
    rw [mul_zpow (env "f") t j, rfj, rtj]
    generalize t ^ (j - 1) = T1
    generalize env "f" ^ (j - 1) = F1
    simp only [h_m, h_n, h_p] at *
    casesm* _ ∧ _
    field_simp
    push_cast
    ring

theorem rubi1234r38Nondeg_holds [CharZero 𝕜] (I : Interp 𝕜) (hlt : ∀ q r : ℚ, I.lt (q : 𝕜) (r : 𝕜) ↔ q < r) :
    AntiderivRecHolds I "x" rule36_nondegenerate.conditions rule36_nondegenerate.body rule36_nondegenerate.result rule36_nondegenerate.integrals := by
  intro env hc t hF
  have ord : ∀ (x y : ℤ), I.lt (x : 𝕜) (y : 𝕜) → x < y := by
    intro x y h
    have h' : I.lt ((x : ℚ) : 𝕜) ((y : ℚ) : 𝕜) := by rw [Rat.cast_intCast, Rat.cast_intCast]; exact h
    exact_mod_cast (hlt _ _).1 h'
  have hn2 : env "n2" = 2 * env "n" := by
    have h := hc (.eq (.var "n2") (.app2 .mul (.int 2) (.var "n"))) (by simp [rule36_nondegenerate]); simpa [Cond.Holds, Defined, eval] using h
  have gn := hc (.gt (.var "n") (.int 0)) (by simp [rule36_nondegenerate])
  rcases hk_m : I.toInt? (env "m") with _ | k
  · exfalso; have h := hF.self_of_nhds; simp [rule36_nondegenerate, Defined, eval, hk_m] at h
  rcases hk_n : I.toInt? (env "n") with _ | j
  · exfalso; have h := hF.self_of_nhds; simp [rule36_nondegenerate, Defined, eval, hk_m, hk_n] at h
  rcases hk_p : I.toInt? (env "p") with _ | q
  · exfalso; have h := hF.self_of_nhds; simp [rule36_nondegenerate, Defined, eval, hk_m, hk_n, hk_p] at h
  have h_m : env "m" = (k : 𝕜) := (I.toInt?_eq _ _).1 hk_m
  have h_n : env "n" = (j : 𝕜) := (I.toInt?_eq _ _).1 hk_n
  have h_p : env "p" = (q : 𝕜) := (I.toInt?_eq _ _).1 hk_p
  have hj : 0 < j := by
    simp only [Cond.Holds, Defined, eval, true_and] at gn; rw [h_n] at gn; exact ord _ _ (by simpa using gn)
  have e2 : I.toInt? (env "n2") = some (2 * j) := (I.toInt?_eq _ _).2 (by rw [hn2, h_n]; push_cast; ring)
  have e2' : I.toInt? (2 * env "n") = some (2 * j) := (I.toInt?_eq _ _).2 (by rw [h_n]; push_cast; ring)
  have em1 : I.toInt? (env "m" + 1) = some (k + 1) := (I.toInt?_eq _ _).2 (by rw [h_m]; push_cast; ring)
  have ep1 : I.toInt? (env "p" + 1) = some (q + 1) := (I.toInt?_eq _ _).2 (by rw [h_p]; push_cast; ring)
  have emn : I.toInt? (env "m" + env "n") = some (k + j) := (I.toInt?_eq _ _).2 (by rw [h_m, h_n]; push_cast; ring)
  have emn' : I.toInt? (env "m" + -1 * env "n") = some (k - j) := (I.toInt?_eq _ _).2 (by rw [h_m, h_n]; push_cast; ring)
  have emj : I.toInt? (env "m" + -env "n") = some (k - j) := (I.toInt?_eq _ _).2 (by rw [h_m, h_n]; push_cast; ring)
  have emj' : I.toInt? (env "m" + -1 * env "n" + 1) = some (k - j + 1) := (I.toInt?_eq _ _).2 (by rw [h_m, h_n]; push_cast; ring)
  have emj1 : I.toInt? (env "m" + -env "n" + 1) = some (k - j + 1) := (I.toInt?_eq _ _).2 (by rw [h_m, h_n]; push_cast; ring)
  have emj1' : I.toInt? (env "m" + 1 + -env "n") = some (k - j + 1) := (I.toInt?_eq _ _).2 (by rw [h_m, h_n]; push_cast; ring)
  have ej1 : I.toInt? (env "n" + -1 * 1) = some (j - 1) := (I.toInt?_eq _ _).2 (by rw [h_n]; push_cast; ring)
  have ej1' : I.toInt? (env "n" + -1) = some (j - 1) := (I.toInt?_eq _ _).2 (by rw [h_n]; push_cast; ring)
  have hsq : ∀ w : 𝕜, w ^ (2 * j) = (w ^ j) ^ 2 := by
    intro w; rw [mul_comm, zpow_mul]; norm_cast
  have hj0 : ¬ j < 0 := by omega
  have hj2 : ¬ 2 * j < 0 := by omega
  have hj1 : ¬ j - 1 < 0 := by omega
  have gm := hc (.gt (.var "m") (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1)))) (by simp [rule36_nondegenerate])
  have hk : j - 1 < k := by
    simp only [Cond.Holds, Defined, eval, true_and] at gm; rw [h_m, h_n] at gm
    exact ord _ _ (by push_cast; simpa [sub_eq_add_neg] using gm)
  have hA0 := hc (.ne (.app2 .mul (.var "c") (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.var "n") (.app2 .add (.app2 .mul (.int 2) (.var "p")) (.int 1)))) (.int 1))) (.int 0)) (by simp [rule36_nondegenerate])
  simp [Cond.Holds, Defined, eval] at hA0
  have hk0 : ¬ k < 0 := by omega
  have hkj : ¬ k - j < 0 := by omega
  have hkj1 : ¬ k - j + 1 < 0 := by omega
  have hBody : ∀ w, Defined I (Function.update env "x" w) rule36_nondegenerate.body → (q < 0 → (env "a" + env "c" * (w ^ j) ^ 2) ≠ 0) := by
    intro w h
    simp [rule36_nondegenerate, Defined, eval, hk_m, hk_n, hk_p, e2, e2', hsq, em1, ep1, emn, emn', emj, emj', emj1, emj1', ej1, ej1', Toolkit.toInt_neg_one, Toolkit.toInt_two, hj0, hj2, hk0] at h
    first | exact h | exact h.2 | (trace_state; sorry)
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rule36_nondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    have h2 := hBody w hw
    simp [Defined, eval, hk_m, hk_n, hk_p, e2, e2', hsq, em1, ep1, emn, emn', emj, emj', emj1, emj1', ej1, ej1', Toolkit.toInt_neg_one, Toolkit.toInt_two, hj0, hj2, hkj]
    first | done | exact h2 | exact fun h => h2 (by omega) | (trace_state; sorry)
  · filter_upwards [hF] with w hw
    have h2 := hBody w hw
    simp [rule36_nondegenerate, Defined, eval, recEnv, hk_m, hk_n, hk_p, e2, e2', hsq, em1, ep1, emn, emn', emj, emj', emj1, emj1', ej1, ej1', Toolkit.toInt_neg_one, Toolkit.toInt_two, hj0, hj2, hj1, hkj1, hA0]
    first | done | exact fun h => h2 (by omega) | (trace_state; sorry)
  · simp only [rule36_nondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hQ0' := hBody t hF.self_of_nhds
    have hQq : (env "a" + env "c" * (t ^ j) ^ 2) ≠ 0 ∨ 0 ≤ q := by
      by_cases h : q < 0
      · exact Or.inl (hQ0' h)
      · exact Or.inr (by omega)
    have hQq1 : (env "a" + env "c" * (t ^ j) ^ 2) ≠ 0 ∨ 0 ≤ q + 1 := by
      rcases hQq with h | h
      · exact Or.inl h
      · exact Or.inr (by omega)
    have hΦ' : HasDerivAt (Φ "I1") ((env "f" * t) ^ (k - j) * (env "a" + env "c" * (t ^ j) ^ 2) ^ q * (env "a" * env "e" * (env "m" + -1 * env "n" + 1) + -1 * env "c" * env "d" * (env "m" + env "n" * (2 * env "p" + 1) + 1) * t ^ j)) t := by
      convert hΦ using 1
      simp [eval, hk_m, hk_n, hk_p, e2, e2', hsq, em1, ep1, emn, emn', emj, emj', emj1, emj1', ej1, ej1', Toolkit.toInt_neg_one, Toolkit.toInt_two]
    have hEF : eval I (Function.update env "x" t) rule36_nondegenerate.body = (env "f" * t) ^ k * (env "d" + env "e" * t ^ j) * (env "a" + env "c" * (t ^ j) ^ 2) ^ q := by
      simp [rule36_nondegenerate, eval, hk_m, hk_n, hk_p, e2, e2', hsq, em1, ep1, emn, emn', emj, emj', emj1, emj1', ej1, ej1', Toolkit.toInt_neg_one, Toolkit.toInt_two]
    have hfun : (fun w => eval I (recEnv env (rule36_nondegenerate.integrals.map (·.1)) Φ "x" w) rule36_nondegenerate.result) =
        fun w => env "e" * env "f" ^ (j - 1) * (env "f" * w) ^ (k - j + 1) * (env "a" + env "c" * (w ^ j) ^ 2) ^ (q + 1) * (env "c" * (env "m" + env "n" * (2 * env "p" + 1) + 1))⁻¹ + -1 * env "f" ^ j * (env "c" * (env "m" + env "n" * (2 * env "p" + 1) + 1))⁻¹ * Φ "I1" w := by
      funext w
      simp [rule36_nondegenerate, eval, recEnv, hk_m, hk_n, hk_p, e2, e2', hsq, em1, ep1, emn, emn', emj, emj', emj1, emj1', ej1, ej1', Toolkit.toInt_neg_one, Toolkit.toInt_two, -mul_eq_mul_right_iff, -mul_eq_mul_left_iff]
      try first | ring1 | simp
    rw [hfun, hEF]
    have hY := hasDerivAt_zpow j t (Or.inr (by omega))
    have hQd : HasDerivAt (fun w => (env "a" + env "c" * (w ^ j) ^ 2)) (env "c" * ((2 : ℕ) * (t ^ j) ^ (2 - 1) * ((j : 𝕜) * t ^ (j - 1)))) t :=
      ((hY.pow 2).const_mul (env "c")).const_add (env "a")
    have hEp := HasDerivAt.comp t (hasDerivAt_zpow (k - j + 1) _ (Or.inr (by omega))) ((hasDerivAt_id' t).const_mul (env "f"))
    have hQp := HasDerivAt.comp t (hasDerivAt_zpow (q + 1) _ hQq1) hQd
    refine ((((hEp.const_mul (env "e" * env "f" ^ (j - 1))).mul hQp).mul_const _).add (hΦ'.const_mul _)).congr_deriv ?_
    simp only [Function.comp_def, Pi.mul_apply, add_sub_cancel_right]
    have za : ∀ (A : 𝕜) (x y : ℤ), 0 ≤ x → 0 ≤ y → A ^ (x + y) = A ^ x * A ^ y := by
      intro A x y hx hy
      lift x to ℕ using hx
      lift y to ℕ using hy
      rw [← Nat.cast_add, zpow_natCast, zpow_natCast, zpow_natCast, pow_add]
    have rk : (env "f" * t) ^ k = (env "f" * t) ^ (k - j) * (env "f" * t) ^ j := by rw [← za _ _ _ (by omega) (by omega)]; congr 1; ring
    have rk1 : (env "f" * t) ^ (k - j + 1) = (env "f" * t) ^ (k - j) * (env "f" * t) := Toolkit.zpow_add_one_of _ _ (Or.inr (by omega))
    have rfj : env "f" ^ j = env "f" ^ (j - 1) * env "f" := by
      rw [← Toolkit.zpow_add_one_of _ _ (Or.inr (by omega)), sub_add_cancel]
    have rtj : t ^ j = t ^ (j - 1) * t := by
      rw [← Toolkit.zpow_add_one_of _ _ (Or.inr (by omega)), sub_add_cancel]
    rw [rk, rk1, Toolkit.zpow_add_one_of _ _ hQq]
    generalize (env "f" * t) ^ (k - j) = Ek
    generalize (env "a" + env "c" * (t ^ j) ^ 2) ^ q = Qp
    rw [mul_zpow (env "f") t j, rfj, rtj]
    generalize t ^ (j - 1) = T1
    generalize env "f" ^ (j - 1) = F1
    simp only [h_m, h_n, h_p] at *
    casesm* _ ∧ _
    field_simp
    push_cast
    ring

theorem rule38_nondegenerate_real : rule38_nondegenerate.Holds .real := rubi1234r40Nondeg_holds Interp.real Interp.real_lt_rat

theorem rule38_nondegenerate_complex : rule38_nondegenerate.Holds .complex := rubi1234r40Nondeg_holds Interp.complex Interp.complex_lt_rat

theorem rule32_nondegenerate_real : rule32_nondegenerate.Holds .real := rubi1234r34Nondeg_holds Interp.real Interp.real_lt_rat

theorem rule32_nondegenerate_complex : rule32_nondegenerate.Holds .complex := rubi1234r34Nondeg_holds Interp.complex Interp.complex_lt_rat

theorem rule36_nondegenerate_real : rule36_nondegenerate.Holds .real := rubi1234r38Nondeg_holds Interp.real Interp.real_lt_rat

theorem rule36_nondegenerate_complex : rule36_nondegenerate.Holds .complex := rubi1234r38Nondeg_holds Interp.complex Interp.complex_lt_rat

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
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 1.2.3.4 #43: rewriting as another integral. -/
theorem rubi1234r43_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (al : PowerAlg I P) (oc : OrdCalc I) :
    AntiderivRecHoldsF I P "x" rule47.conditions
      rule47.body rule47.result
      rule47.integrals := by
  intro env hcs t hF
  simp [rule47, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "n" = n, env "n2" = n2, env "q" = q at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hba, hbb, hbc⟩, ⟨hbd, hbe⟩, hbf⟩ := hF
  obtain ⟨he1, hn1, hi1, ho1, hi2, -⟩ := hcs
  subst he1
  have ho1n := oc.ne _ _ ho1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  have hbd0 := K.ne_zero _ _ hbd.self_of_nhds
  have hbe0 := K.ne_zero _ _ hbe.self_of_nhds
  have hbf0 := K.ne_of_closed_neg_one hbf.self_of_nhds
  refine ⟨by tauto, fun Φ h1 => ?_⟩
  refine (h1).congr_deriv ?_
  have hbbw := al.ne_zero _ _ hbb.self_of_nhds
  have hp1 : P.pow t (2 * n) = (P.pow t n) ^ 2 := by
    have h := (PowerAlg.combo K al (2) (0) (0) (2 * n) hbb.self_of_nhds hbb.self_of_nhds
      (by push_cast; ring)).2
    rw [h]
    simp only [zpow_ofNat, mul_one, pow_zero]
  simp only [hp1]
  clear hba hbb hbc hbd hbe hbf h1 hp1
  generalize P.pow (d + e * P.pow t n) q = W1 at *
  generalize P.pow (f * t) m = W2 at *
  generalize P.pow t (2 * n) = W3 at *
  generalize P.pow t n = W4 at *
  have hba_f : f ≠ 0 := by
    rintro rfl
    simp at hba0
  have hba_t : t ≠ 0 := by
    rintro rfl
    simp at hba0
  generalize hz3 : d + e * W4 = z3 at *
  generalize hz6 : a + b * W4 + c * W3 = z6 at *
  generalize hw1 : b ^ 2 + -(4 * a * c) = w1 at *
  field_simp

theorem rule47_fractional_real : rule47.HoldsF .real :=
  rubi1234r43_holdsF Interp.real PowerExt.real PowerCalc.real PowerAlg.real OrdCalc.real

theorem rule47_fractional_complex : rule47.HoldsF .complex :=
  rubi1234r43_holdsF Interp.complex PowerExt.complex PowerCalc.complex PowerAlg.complex
    OrdCalc.complex

omit [CharZero 𝕜] in
/-- 1.2.3.4 #44: rewriting as another integral. -/
theorem rubi1234r44_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (al : PowerAlg I P) (oc : OrdCalc I) :
    AntiderivRecHoldsF I P "x" rule48.conditions
      rule48.body rule48.result
      rule48.integrals := by
  intro env hcs t hF
  simp [rule48, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "m" = m, env
    "n" = n, env "n2" = n2, env "q" = q at *
  simp only [K.pow_neg_one] at *
  obtain ⟨⟨hba, hbb, hbc⟩, hbd, hbe⟩ := hF
  obtain ⟨he1, hi1, ho1, hi2, -⟩ := hcs
  subst he1
  have ho1n := oc.ne _ _ ho1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  have hbd0 := K.ne_zero _ _ hbd.self_of_nhds
  have hbe0 := K.ne_of_closed_neg_one hbe.self_of_nhds
  refine ⟨by tauto, fun Φ h1 => ?_⟩
  refine (h1).congr_deriv ?_
  have hbbw := al.ne_zero _ _ hbb.self_of_nhds
  have hp1 : P.pow t (2 * n) = (P.pow t n) ^ 2 := by
    have h := (PowerAlg.combo K al (2) (0) (0) (2 * n) hbb.self_of_nhds hbb.self_of_nhds
      (by push_cast; ring)).2
    rw [h]
    simp only [zpow_ofNat, mul_one, pow_zero]
  simp only [hp1]
  clear hba hbb hbc hbd hbe h1 hp1
  generalize P.pow (d + e * P.pow t n) q = W1 at *
  generalize P.pow (f * t) m = W2 at *
  generalize P.pow t (2 * n) = W3 at *
  generalize P.pow t n = W4 at *
  have hba_f : f ≠ 0 := by
    rintro rfl
    simp at hba0
  have hba_t : t ≠ 0 := by
    rintro rfl
    simp at hba0
  generalize hz3 : d + e * W4 = z3 at *
  generalize hz5 : a + c * W3 = z5 at *
  field_simp

theorem rule48_fractional_real : rule48.HoldsF .real :=
  rubi1234r44_holdsF Interp.real PowerExt.real PowerCalc.real PowerAlg.real OrdCalc.real

theorem rule48_fractional_complex : rule48.HoldsF .complex :=
  rubi1234r44_holdsF Interp.complex PowerExt.complex PowerCalc.complex PowerAlg.complex
    OrdCalc.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- #39: raising the exponent of `f x` by `n`. -/
theorem rubi1234r39Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" rule37_nondegenerate.conditions
      rule37_nondegenerate.body
      rule37_nondegenerate.result rule37_nondegenerate.integrals := by
  intro env hcs t hF
  simp [rule37_nondegenerate, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "p" = p, env "n" = n, env "n2" = n2 at *
  obtain ⟨rfl, -, hn, -, -, -, ⟨ha, -⟩, hm⟩ := hcs
  obtain ⟨N, hn⟩ := hn
  obtain rfl := (I.toInt?_eq _ _).1 hn
  have e2 (x : 𝕜) : P.pow x (2 * (N : 𝕜)) = x ^ (2 * N) := by exact_mod_cast K.pow_int x (2 * N)
  simp only [e2, K.pow_int, K.pow_neg_one] at *
  obtain ⟨⟨hX, hN⟩, ⟨-, hN2⟩, hQ⟩ := hF
  have hX1 := hX.self_of_nhds; have hQ1 := hQ.self_of_nhds
  have hX0 := K.ne_zero _ _ hX1; have hQ0 := K.ne_zero _ _ hQ1
  have hf := left_ne_zero_of_mul hX0; have ht := right_ne_zero_of_mul hX0
  have hfN := K.int_defined f N hf
  have hT0 : t ^ N ≠ 0 := zpow_ne_zero N ht
  have hF0 : f ^ N ≠ 0 := zpow_ne_zero N hf
  have hXr := hX.mono fun x hx => K.defined_add_int (1) hx
  have hXi := hX.mono fun x hx => K.defined_add_int (N) hx
  have hQi := hQ.mono fun x hx => K.defined_add_int (1) hx
  push_cast at hXr hXi hQi
  refine ⟨by tauto, fun Φ hΦ => ⟨by simp_all, ?_⟩⟩
  have h := (((K.hasDerivAt_scale hXr.self_of_nhds).mul (K.hasDerivAt_comp'
    (f := fun v => a + b * v ^ N + c * v ^ (2 * N)) hQi.self_of_nhds
      (Toolkit.section1_2_3_4_hasDerivAt_trinomial a b c N ht))).const_mul (d * (a * f * (m + 1))⁻¹)).add
    (hΦ.const_mul ((a * f ^ N * (m + 1))⁻¹))
  convert h using 1
  · funext v; simp only [Pi.add_apply, Pi.mul_apply]; ring
  rw [K.pow_eq (1) hX0 (show m + 1 = m + ((1 : ℤ) : 𝕜) by push_cast; ring), K.pow_eq N hX0
    (show m + (N : 𝕜) = m + (N : 𝕜) from rfl),
    K.pow_eq (1) hQ0 (show p + 1 = p + ((1 : ℤ) : 𝕜) by push_cast; ring)]
  have hTT : t ^ (2 * N) = (t ^ N) ^ 2 := by rw [mul_comm, zpow_mul]; exact zpow_ofNat _ 2
  generalize P.pow (f * t) m = U, P.pow (a + b * t ^ N + c * t ^ (2 * N)) p = W
  simp only [zpow_one, mul_zpow, hTT] at hQ0 ⊢
  generalize t ^ N = T, f ^ N = F at *
  generalize hq : a + b * T + c * T ^ 2 = q at hQ0 ⊢
  field_simp
  rw [← hq]
  ring

theorem rule37_nondegenerate_fractional_real : rule37_nondegenerate.HoldsF .real :=
  rubi1234r39Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rule37_nondegenerate_fractional_complex : rule37_nondegenerate.HoldsF .complex :=
  rubi1234r39Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex

omit [CharZero 𝕜] in
/-- #40: raising the exponent of `f x` by `n`, `b = 0`. -/
theorem rubi1234r40Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" rule38_nondegenerate.conditions
      rule38_nondegenerate.body
      rule38_nondegenerate.result rule38_nondegenerate.integrals := by
  intro env hcs t hF
  simp [rule38_nondegenerate, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "m" = m, env
    "p" = p, env "n" = n, env "n2" = n2 at *
  obtain ⟨rfl, hn, -, -, -, ⟨⟨ha, -⟩, hm⟩, -, -, -⟩ := hcs
  obtain ⟨N, hn⟩ := hn
  obtain rfl := (I.toInt?_eq _ _).1 hn
  have e2 (x : 𝕜) : P.pow x (2 * (N : 𝕜)) = x ^ (2 * N) := by exact_mod_cast K.pow_int x (2 * N)
  simp only [e2, K.pow_int, K.pow_neg_one] at *
  obtain ⟨⟨hX, hN⟩, hN2, hQ⟩ := hF
  have hX1 := hX.self_of_nhds; have hQ1 := hQ.self_of_nhds
  have hX0 := K.ne_zero _ _ hX1; have hQ0 := K.ne_zero _ _ hQ1
  have hf := left_ne_zero_of_mul hX0; have ht := right_ne_zero_of_mul hX0
  have hfN := K.int_defined f N hf
  have hT0 : t ^ N ≠ 0 := zpow_ne_zero N ht
  have hF0 : f ^ N ≠ 0 := zpow_ne_zero N hf
  have hXr := hX.mono fun x hx => K.defined_add_int (1) hx
  have hXi := hX.mono fun x hx => K.defined_add_int (N) hx
  have hQi := hQ.mono fun x hx => K.defined_add_int (1) hx
  push_cast at hXr hXi hQi
  refine ⟨by tauto, fun Φ hΦ => ⟨by simp_all, ?_⟩⟩
  have h := (((K.hasDerivAt_scale hXr.self_of_nhds).mul (K.hasDerivAt_comp'
    (f := fun v => a + c * v ^ (2 * N)) hQi.self_of_nhds
      (Toolkit.hasDerivAt_evenPower a c N ht))).const_mul (d * (a * f * (m + 1))⁻¹)).add
    (hΦ.const_mul ((a * f ^ N * (m + 1))⁻¹))
  convert h using 1
  · funext v; simp only [Pi.add_apply, Pi.mul_apply]; ring
  rw [K.pow_eq (1) hX0 (show m + 1 = m + ((1 : ℤ) : 𝕜) by push_cast; ring), K.pow_eq N hX0
    (show m + (N : 𝕜) = m + (N : 𝕜) from rfl),
    K.pow_eq (1) hQ0 (show p + 1 = p + ((1 : ℤ) : 𝕜) by push_cast; ring)]
  have hTT : t ^ (2 * N) = (t ^ N) ^ 2 := by rw [mul_comm, zpow_mul]; exact zpow_ofNat _ 2
  generalize P.pow (f * t) m = U, P.pow (a + c * t ^ (2 * N)) p = W
  simp only [zpow_one, mul_zpow, hTT] at hQ0 ⊢
  generalize t ^ N = T, f ^ N = F at *
  generalize hq : a + c * T ^ 2 = q at hQ0 ⊢
  field_simp
  rw [← hq]
  ring

theorem rule38_nondegenerate_fractional_real : rule38_nondegenerate.HoldsF .real :=
  rubi1234r40Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rule38_nondegenerate_fractional_complex : rule38_nondegenerate.HoldsF .complex :=
  rubi1234r40Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex

/-- #37: lowering the exponent of `f x` by `n`. -/
theorem rubi1234r37Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" rule35_nondegenerate.conditions
      rule35_nondegenerate.body
      rule35_nondegenerate.result rule35_nondegenerate.integrals := by
  intro env hcs t hF
  simp [rule35_nondegenerate, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "p" = p, env "n" = n, env "n2" = n2 at *
  obtain ⟨rfl, -, hn, -, -, -, -, hc, hs⟩ := hcs
  obtain ⟨N, hn⟩ := hn
  obtain rfl := (I.toInt?_eq _ _).1 hn
  have e2 (x : 𝕜) : P.pow x (2 * (N : 𝕜)) = x ^ (2 * N) := by exact_mod_cast K.pow_int x (2 * N)
  simp only [e2, K.pow_int, K.pow_neg_one] at *
  obtain ⟨⟨hX, hN⟩, ⟨-, hN2⟩, hQ⟩ := hF
  have hX1 := hX.self_of_nhds; have hQ1 := hQ.self_of_nhds
  have hX0 := K.ne_zero _ _ hX1; have hQ0 := K.ne_zero _ _ hQ1
  have hf := left_ne_zero_of_mul hX0; have ht := right_ne_zero_of_mul hX0
  have hfN := K.int_defined f N hf
  have hT0 : t ^ N ≠ 0 := zpow_ne_zero N ht
  have hF0 : f ^ N ≠ 0 := zpow_ne_zero N hf
  have hXr := hX.mono fun x hx => K.defined_add_int (-N + 1) hx
  have hXi := hX.mono fun x hx => K.defined_add_int (-N) hx
  have hQi := hQ.mono fun x hx => K.defined_add_int (1) hx
  have hfM := K.int_defined f (N + -1) hf
  have hfp : P.pow f ((N : 𝕜) + -1) = f ^ N * f⁻¹ := by
    rw [← zpow_neg_one, ← zpow_add₀ hf]; exact_mod_cast K.pow_int f (N + -1)
  push_cast at hXr hXi hQi hfM
  simp only [← add_assoc] at hXr
  refine ⟨by tauto, fun Φ hΦ => ⟨by simp_all, ?_⟩⟩
  simp only [hfp]
  have h := (((K.hasDerivAt_scale hXr.self_of_nhds).mul (K.hasDerivAt_comp'
    (f := fun v => a + b * v ^ N + c * v ^ (2 * N)) hQi.self_of_nhds
      (Toolkit.section1_2_3_4_hasDerivAt_trinomial a b c N ht))).const_mul (e * (f ^ N * f⁻¹) *
      (c * (m + (N : 𝕜) * (2 * p + 1) + 1))⁻¹)).add
    (hΦ.const_mul (-(f ^ N * (c * (m + (N : 𝕜) * (2 * p + 1) + 1))⁻¹)))
  convert h using 1
  · funext v; simp only [Pi.add_apply, Pi.mul_apply]; ring
  rw [K.pow_eq (-N + 1) hX0 (show m + -(N : 𝕜) + 1 = m + ((-N + 1 : ℤ) : 𝕜) by push_cast; ring),
    K.pow_eq (-N) hX0 (show m + -(N : 𝕜) = m + ((-N : ℤ) : 𝕜) by push_cast; ring),
    K.pow_eq (1) hQ0 (show p + 1 = p + ((1 : ℤ) : 𝕜) by push_cast; ring)]
  have hTT : t ^ (2 * N) = (t ^ N) ^ 2 := by rw [mul_comm, zpow_mul]; exact zpow_ofNat _ 2
  generalize P.pow (f * t) m = U, P.pow (a + b * t ^ N + c * t ^ (2 * N)) p = W
  simp only [zpow_add₀ hX0, zpow_neg, zpow_one, mul_zpow, hTT] at hQ0 ⊢
  generalize t ^ N = T, f ^ N = F at *
  generalize hq : a + b * T + c * T ^ 2 = q at hQ0 ⊢
  field_simp
  rw [← hq]
  ring

theorem rule35_nondegenerate_fractional_real : rule35_nondegenerate.HoldsF .real :=
  rubi1234r37Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rule35_nondegenerate_fractional_complex : rule35_nondegenerate.HoldsF .complex :=
  rubi1234r37Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex

/-- #38: lowering the exponent of `f x` by `n`, `b = 0`. -/
theorem rubi1234r38Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" rule36_nondegenerate.conditions
      rule36_nondegenerate.body
      rule36_nondegenerate.result rule36_nondegenerate.integrals := by
  intro env hcs t hF
  simp [rule36_nondegenerate, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "m" = m, env
    "p" = p, env "n" = n, env "n2" = n2 at *
  obtain ⟨rfl, hn, -, -, -, -, hc, hs⟩ := hcs
  obtain ⟨N, hn⟩ := hn
  obtain rfl := (I.toInt?_eq _ _).1 hn
  have e2 (x : 𝕜) : P.pow x (2 * (N : 𝕜)) = x ^ (2 * N) := by exact_mod_cast K.pow_int x (2 * N)
  simp only [e2, K.pow_int, K.pow_neg_one] at *
  obtain ⟨⟨hX, hN⟩, hN2, hQ⟩ := hF
  have hX1 := hX.self_of_nhds; have hQ1 := hQ.self_of_nhds
  have hX0 := K.ne_zero _ _ hX1; have hQ0 := K.ne_zero _ _ hQ1
  have hf := left_ne_zero_of_mul hX0; have ht := right_ne_zero_of_mul hX0
  have hfN := K.int_defined f N hf
  have hT0 : t ^ N ≠ 0 := zpow_ne_zero N ht
  have hF0 : f ^ N ≠ 0 := zpow_ne_zero N hf
  have hXr := hX.mono fun x hx => K.defined_add_int (-N + 1) hx
  have hXi := hX.mono fun x hx => K.defined_add_int (-N) hx
  have hQi := hQ.mono fun x hx => K.defined_add_int (1) hx
  have hfM := K.int_defined f (N + -1) hf
  have hfp : P.pow f ((N : 𝕜) + -1) = f ^ N * f⁻¹ := by
    rw [← zpow_neg_one, ← zpow_add₀ hf]; exact_mod_cast K.pow_int f (N + -1)
  push_cast at hXr hXi hQi hfM
  simp only [← add_assoc] at hXr
  refine ⟨by tauto, fun Φ hΦ => ⟨by simp_all, ?_⟩⟩
  simp only [hfp]
  have h := (((K.hasDerivAt_scale hXr.self_of_nhds).mul (K.hasDerivAt_comp'
    (f := fun v => a + c * v ^ (2 * N)) hQi.self_of_nhds
      (Toolkit.hasDerivAt_evenPower a c N ht))).const_mul (e * (f ^ N * f⁻¹) *
      (c * (m + (N : 𝕜) * (2 * p + 1) + 1))⁻¹)).add
    (hΦ.const_mul (-(f ^ N * (c * (m + (N : 𝕜) * (2 * p + 1) + 1))⁻¹)))
  convert h using 1
  · funext v; simp only [Pi.add_apply, Pi.mul_apply]; ring
  rw [K.pow_eq (-N + 1) hX0 (show m + -(N : 𝕜) + 1 = m + ((-N + 1 : ℤ) : 𝕜) by push_cast; ring),
    K.pow_eq (-N) hX0 (show m + -(N : 𝕜) = m + ((-N : ℤ) : 𝕜) by push_cast; ring),
    K.pow_eq (1) hQ0 (show p + 1 = p + ((1 : ℤ) : 𝕜) by push_cast; ring)]
  have hTT : t ^ (2 * N) = (t ^ N) ^ 2 := by rw [mul_comm, zpow_mul]; exact zpow_ofNat _ 2
  generalize P.pow (f * t) m = U, P.pow (a + c * t ^ (2 * N)) p = W
  simp only [zpow_add₀ hX0, zpow_neg, zpow_one, mul_zpow, hTT] at hQ0 ⊢
  generalize t ^ N = T, f ^ N = F at *
  generalize hq : a + c * T ^ 2 = q at hQ0 ⊢
  field_simp
  rw [← hq]
  ring

theorem rule36_nondegenerate_fractional_real : rule36_nondegenerate.HoldsF .real :=
  rubi1234r38Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rule36_nondegenerate_fractional_complex : rule36_nondegenerate.HoldsF .complex :=
  rubi1234r38Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex

/-- #34: raising the exponent of the trinomial and lowering that of `f x`, `b = 0`. -/
theorem rubi1234r34Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" rule32_nondegenerate.conditions
      rule32_nondegenerate.body
      rule32_nondegenerate.result rule32_nondegenerate.integrals := by
  intro env hcs t hF
  simp [rule32_nondegenerate, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "m" = m, env
    "p" = p, env "n" = n, env "n2" = n2 at *
  obtain ⟨rfl, hn, -, -, -, -, ⟨⟨ha, hc⟩, hN0⟩, hp⟩ := hcs
  obtain ⟨N, hn⟩ := hn
  obtain rfl := (I.toInt?_eq _ _).1 hn
  have e2 (x : 𝕜) : P.pow x (2 * (N : 𝕜)) = x ^ (2 * N) := by exact_mod_cast K.pow_int x (2 * N)
  simp only [e2, K.pow_int, K.pow_neg_one] at *
  obtain ⟨⟨hX, hN⟩, hN2, hQ⟩ := hF
  have hX1 := hX.self_of_nhds; have hQ1 := hQ.self_of_nhds
  have hX0 := K.ne_zero _ _ hX1; have hQ0 := K.ne_zero _ _ hQ1
  have hf := left_ne_zero_of_mul hX0; have ht := right_ne_zero_of_mul hX0
  have hfN := K.int_defined f N hf
  have hT0 : t ^ N ≠ 0 := zpow_ne_zero N ht
  have hF0 : f ^ N ≠ 0 := zpow_ne_zero N hf
  have hXr := hX.mono fun x hx => K.defined_add_int (-N + 1) hx
  have hXi := hX.mono fun x hx => K.defined_add_int (-N) hx
  have hQi := hQ.mono fun x hx => K.defined_add_int (1) hx
  have hfM := K.int_defined f (N + -1) hf
  have hfp : P.pow f ((N : 𝕜) + -1) = f ^ N * f⁻¹ := by
    rw [← zpow_neg_one, ← zpow_add₀ hf]; exact_mod_cast K.pow_int f (N + -1)
  push_cast at hXr hXi hQi hfM
  simp only [← add_assoc] at hXr
  refine ⟨by tauto, fun Φ hΦ => ⟨by simp_all, ?_⟩⟩
  simp only [hfp]
  have h := ((((K.hasDerivAt_scale hXr.self_of_nhds).mul (K.hasDerivAt_comp'
    (f := fun v => a + c * v ^ (2 * N)) hQi.self_of_nhds (Toolkit.hasDerivAt_evenPower a c N ht))).mul
    (Toolkit.hasDerivAt_affineZpow (a * e) (-(c * d)) N ht)).const_mul
      ((f ^ N * f⁻¹) * (2 * a * c * N * (p + 1))⁻¹)).add
    (hΦ.const_mul (f ^ N * (2 * a * c * N * (p + 1))⁻¹))
  convert h using 1
  · funext v; simp only [Pi.add_apply, Pi.mul_apply]; ring
  simp only [Pi.mul_apply]
  rw [K.pow_eq (-N + 1) hX0 (show m + -(N : 𝕜) + 1 = m + ((-N + 1 : ℤ) : 𝕜) by push_cast; ring),
    K.pow_eq (-N) hX0 (show m + -(N : 𝕜) = m + ((-N : ℤ) : 𝕜) by push_cast; ring),
    K.pow_eq (1) hQ0 (show p + 1 = p + ((1 : ℤ) : 𝕜) by push_cast; ring)]
  have hTT : t ^ (2 * N) = (t ^ N) ^ 2 := by rw [mul_comm, zpow_mul]; exact zpow_ofNat _ 2
  generalize P.pow (f * t) m = U, P.pow (a + c * t ^ (2 * N)) p = W
  simp only [zpow_add₀ hX0, zpow_neg, zpow_one, mul_zpow, hTT] at hQ0 ⊢
  generalize t ^ N = T, f ^ N = F at *
  generalize hq : a + c * T ^ 2 = q at hQ0 ⊢
  field_simp
  rw [← hq]
  ring

theorem rule32_nondegenerate_fractional_real : rule32_nondegenerate.HoldsF .real :=
  rubi1234r34Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rule32_nondegenerate_fractional_complex : rule32_nondegenerate.HoldsF .complex :=
  rubi1234r34Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex

omit [CharZero 𝕜] in
/-- #31: lowering the exponent of the trinomial. -/
theorem rubi1234r31Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" rule29_nondegenerate.conditions
      rule29_nondegenerate.body
      rule29_nondegenerate.result rule29_nondegenerate.integrals := by
  intro env hcs t hF
  simp [rule29_nondegenerate, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "p" = p, env "n" = n, env "n2" = n2 at *
  obtain ⟨rfl, -, hn, -, -, -, -, -, ⟨⟨hc, -⟩, hr⟩, hs⟩ := hcs
  obtain ⟨N, hn⟩ := hn
  obtain rfl := (I.toInt?_eq _ _).1 hn
  have e2 (x : 𝕜) : P.pow x (2 * (N : 𝕜)) = x ^ (2 * N) := by exact_mod_cast K.pow_int x (2 * N)
  simp only [e2, K.pow_int, K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hX, hN⟩, ⟨-, hN2⟩, hQ⟩ := hF
  have hX1 := hX.self_of_nhds; have hQ1 := hQ.self_of_nhds
  have hX0 := K.ne_zero _ _ hX1; have hQ0 := K.ne_zero _ _ hQ1
  have hf := left_ne_zero_of_mul hX0; have ht := right_ne_zero_of_mul hX0
  have hfN := K.int_defined f N hf
  have hT0 : t ^ N ≠ 0 := zpow_ne_zero N ht
  have hF0 : f ^ N ≠ 0 := zpow_ne_zero N hf
  have hXr := hX.mono fun x hx => K.defined_add_int (1) hx
  have hQi := hQ.mono fun x hx => K.defined_add_int (-1) hx
  push_cast at hXr hQi
  refine ⟨by tauto, fun Φ hΦ => ⟨by simp_all, ?_⟩⟩
  have h := ((((K.hasDerivAt_scale hXr.self_of_nhds).mul (K.hasDerivAt_comp'
    (f := fun v => a + b * v ^ N + c * v ^ (2 * N)) hQ1 (Toolkit.section1_2_3_4_hasDerivAt_trinomial a b c N ht))).mul
    (Toolkit.hasDerivAt_affineZpow (b * e * N * p + c * d * (m + (N : 𝕜) * (2 * p + 1) + 1))
      (c * e * (2 * (N : 𝕜) * p + m + 1)) N ht)).const_mul
      ((c * f * (2 * (N : 𝕜) * p + m + 1) * (m + (N : 𝕜) * (2 * p + 1) + 1))⁻¹)).add
    (hΦ.const_mul (N * p * (c * (2 * (N : 𝕜) * p + m + 1) * (m + (N : 𝕜) * (2 * p + 1) + 1))⁻¹))
  convert h using 1
  · funext v; simp only [Pi.add_apply, Pi.mul_apply]; ring
  simp only [Pi.mul_apply]
  rw [K.pow_eq (1) hX0 (show m + 1 = m + ((1 : ℤ) : 𝕜) by push_cast; ring),
    K.pow_eq (-1) hQ0 (show p + -1 = p + ((-1 : ℤ) : 𝕜) by push_cast; ring)]
  have hTT : t ^ (2 * N) = (t ^ N) ^ 2 := by rw [mul_comm, zpow_mul]; exact zpow_ofNat _ 2
  generalize P.pow (f * t) m = U, P.pow (a + b * t ^ N + c * t ^ (2 * N)) p = W
  simp only [zpow_neg, zpow_one, hTT] at hQ0 ⊢
  generalize t ^ N = T, f ^ N = F at *
  generalize hq : a + b * T + c * T ^ 2 = q at hQ0 ⊢
  field_simp
  rw [← hq]
  ring

theorem rule29_nondegenerate_fractional_real : rule29_nondegenerate.HoldsF .real :=
  rubi1234r31Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rule29_nondegenerate_fractional_complex : rule29_nondegenerate.HoldsF .complex :=
  rubi1234r31Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex

omit [CharZero 𝕜] in
/-- #32: lowering the exponent of the trinomial, `b = 0`. -/
theorem rubi1234r32Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" rule30_nondegenerate.conditions
      rule30_nondegenerate.body
      rule30_nondegenerate.result rule30_nondegenerate.integrals := by
  intro env hcs t hF
  simp [rule30_nondegenerate, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "m" = m, env
    "p" = p, env "n" = n, env "n2" = n2 at *
  obtain ⟨rfl, hn, -, -, -, -, -, ⟨⟨hc, -⟩, hr⟩, hs⟩ := hcs
  obtain ⟨N, hn⟩ := hn
  obtain rfl := (I.toInt?_eq _ _).1 hn
  have e2 (x : 𝕜) : P.pow x (2 * (N : 𝕜)) = x ^ (2 * N) := by exact_mod_cast K.pow_int x (2 * N)
  simp only [e2, K.pow_int, K.pow_neg_one] at *
  obtain ⟨⟨hX, hN⟩, hN2, hQ⟩ := hF
  have hX1 := hX.self_of_nhds; have hQ1 := hQ.self_of_nhds
  have hX0 := K.ne_zero _ _ hX1; have hQ0 := K.ne_zero _ _ hQ1
  have hf := left_ne_zero_of_mul hX0; have ht := right_ne_zero_of_mul hX0
  have hfN := K.int_defined f N hf
  have hT0 : t ^ N ≠ 0 := zpow_ne_zero N ht
  have hF0 : f ^ N ≠ 0 := zpow_ne_zero N hf
  have hXr := hX.mono fun x hx => K.defined_add_int (1) hx
  have hQi := hQ.mono fun x hx => K.defined_add_int (-1) hx
  push_cast at hXr hQi
  refine ⟨by tauto, fun Φ hΦ => ⟨by simp_all, ?_⟩⟩
  have h := ((((K.hasDerivAt_scale hXr.self_of_nhds).mul (K.hasDerivAt_comp'
    (f := fun v => a + c * v ^ (2 * N)) hQ1 (Toolkit.hasDerivAt_evenPower a c N ht))).mul
    (Toolkit.hasDerivAt_affineZpow (c * d * (m + (N : 𝕜) * (2 * p + 1) + 1))
      (c * e * (2 * (N : 𝕜) * p + m + 1)) N ht)).const_mul
      ((c * f * (2 * (N : 𝕜) * p + m + 1) * (m + (N : 𝕜) * (2 * p + 1) + 1))⁻¹)).add
    (hΦ.const_mul (2 * a * N * p * ((2 * (N : 𝕜) * p + m + 1) * (m + (N : 𝕜) * (2 * p + 1) + 1))⁻¹))
  convert h using 1
  · funext v; simp only [Pi.add_apply, Pi.mul_apply]; ring
  simp only [Pi.mul_apply]
  rw [K.pow_eq (1) hX0 (show m + 1 = m + ((1 : ℤ) : 𝕜) by push_cast; ring),
    K.pow_eq (-1) hQ0 (show p + -1 = p + ((-1 : ℤ) : 𝕜) by push_cast; ring)]
  have hTT : t ^ (2 * N) = (t ^ N) ^ 2 := by rw [mul_comm, zpow_mul]; exact zpow_ofNat _ 2
  generalize P.pow (f * t) m = U, P.pow (a + c * t ^ (2 * N)) p = W
  simp only [zpow_neg, zpow_one, hTT] at hQ0 ⊢
  generalize t ^ N = T, f ^ N = F at *
  generalize hq : a + c * T ^ 2 = q at hQ0 ⊢
  field_simp
  rw [← hq]
  ring

theorem rule30_nondegenerate_fractional_real : rule30_nondegenerate.HoldsF .real :=
  rubi1234r32Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rule30_nondegenerate_fractional_complex : rule30_nondegenerate.HoldsF .complex :=
  rubi1234r32Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex

/-- #35: raising the exponent of the trinomial. -/
theorem rubi1234r35Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" rule33_nondegenerate.conditions
      rule33_nondegenerate.body
      rule33_nondegenerate.result rule33_nondegenerate.integrals := by
  intro env hcs t hF
  simp [rule33_nondegenerate, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "p" = p, env "n" = n, env "n2" = n2 at *
  obtain ⟨rfl, -, hn, -, -, -, ⟨⟨⟨ha, -⟩, hN0⟩, hp⟩, hr⟩ := hcs
  obtain ⟨N, hn⟩ := hn
  obtain rfl := (I.toInt?_eq _ _).1 hn
  have e2 (x : 𝕜) : P.pow x (2 * (N : 𝕜)) = x ^ (2 * N) := by exact_mod_cast K.pow_int x (2 * N)
  simp only [e2, K.pow_int, K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hX, hN⟩, ⟨-, hN2⟩, hQ⟩ := hF
  have hX1 := hX.self_of_nhds; have hQ1 := hQ.self_of_nhds
  have hX0 := K.ne_zero _ _ hX1; have hQ0 := K.ne_zero _ _ hQ1
  have hf := left_ne_zero_of_mul hX0; have ht := right_ne_zero_of_mul hX0
  have hfN := K.int_defined f N hf
  have hT0 : t ^ N ≠ 0 := zpow_ne_zero N ht
  have hF0 : f ^ N ≠ 0 := zpow_ne_zero N hf
  have hXr := hX.mono fun x hx => K.defined_add_int (1) hx
  have hQi := hQ.mono fun x hx => K.defined_add_int (1) hx
  push_cast at hXr hQi
  refine ⟨by tauto, fun Φ hΦ => ⟨by simp_all, ?_⟩⟩
  have h := ((((K.hasDerivAt_scale hXr.self_of_nhds).mul (K.hasDerivAt_comp'
    (f := fun v => a + b * v ^ N + c * v ^ (2 * N)) hQi.self_of_nhds
      (Toolkit.section1_2_3_4_hasDerivAt_trinomial a b c N ht))).mul
    (Toolkit.hasDerivAt_affineZpow (d * (b ^ 2 + -(2 * a * c)) + -(a * b * e)) ((b * d + -(2 * a * e)) * c)
      N ht)).const_mul (-(a * f * N * (p + 1) * (b ^ 2 + -(4 * a * c)))⁻¹)).add
    (hΦ.const_mul ((a * N * (p + 1) * (b ^ 2 + -(4 * a * c)))⁻¹))
  convert h using 1
  · funext v; simp only [Pi.add_apply, Pi.mul_apply]; ring
  simp only [Pi.mul_apply]
  rw [K.pow_eq (1) hX0 (show m + 1 = m + ((1 : ℤ) : 𝕜) by push_cast; ring),
    K.pow_eq (1) hQ0 (show p + 1 = p + ((1 : ℤ) : 𝕜) by push_cast; ring)]
  have hTT : t ^ (2 * N) = (t ^ N) ^ 2 := by rw [mul_comm, zpow_mul]; exact zpow_ofNat _ 2
  generalize P.pow (f * t) m = U, P.pow (a + b * t ^ N + c * t ^ (2 * N)) p = W
  simp only [zpow_one, hTT] at hQ0 ⊢
  generalize t ^ N = T, f ^ N = F at *
  generalize hq : a + b * T + c * T ^ 2 = q at hQ0 ⊢
  generalize hs : b ^ 2 + -(4 * a * c) = s at hr ⊢
  field_simp
  rw [← hq, ← hs]
  ring

theorem rule33_nondegenerate_fractional_real : rule33_nondegenerate.HoldsF .real :=
  rubi1234r35Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rule33_nondegenerate_fractional_complex : rule33_nondegenerate.HoldsF .complex :=
  rubi1234r35Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex

/-- #36: raising the exponent of the trinomial, `b = 0`. -/
theorem rubi1234r36Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" rule34_nondegenerate.conditions
      rule34_nondegenerate.body
      rule34_nondegenerate.result rule34_nondegenerate.integrals := by
  intro env hcs t hF
  simp [rule34_nondegenerate, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "m" = m, env
    "p" = p, env "n" = n, env "n2" = n2 at *
  obtain ⟨rfl, hn, -, -, -, ⟨⟨ha, -⟩, hN0⟩, hp⟩ := hcs
  obtain ⟨N, hn⟩ := hn
  obtain rfl := (I.toInt?_eq _ _).1 hn
  have e2 (x : 𝕜) : P.pow x (2 * (N : 𝕜)) = x ^ (2 * N) := by exact_mod_cast K.pow_int x (2 * N)
  simp only [e2, K.pow_int, K.pow_neg_one] at *
  obtain ⟨⟨hX, hN⟩, hN2, hQ⟩ := hF
  have hX1 := hX.self_of_nhds; have hQ1 := hQ.self_of_nhds
  have hX0 := K.ne_zero _ _ hX1; have hQ0 := K.ne_zero _ _ hQ1
  have hf := left_ne_zero_of_mul hX0; have ht := right_ne_zero_of_mul hX0
  have hfN := K.int_defined f N hf
  have hT0 : t ^ N ≠ 0 := zpow_ne_zero N ht
  have hF0 : f ^ N ≠ 0 := zpow_ne_zero N hf
  have hXr := hX.mono fun x hx => K.defined_add_int (1) hx
  have hQi := hQ.mono fun x hx => K.defined_add_int (1) hx
  push_cast at hXr hQi
  refine ⟨by tauto, fun Φ hΦ => ⟨by simp_all, ?_⟩⟩
  have h := ((((K.hasDerivAt_scale hXr.self_of_nhds).mul (K.hasDerivAt_comp'
    (f := fun v => a + c * v ^ (2 * N)) hQi.self_of_nhds (Toolkit.hasDerivAt_evenPower a c N ht))).mul
    (Toolkit.hasDerivAt_affineZpow (d) (e) N ht)).const_mul (-(2 * a * f * N * (p + 1))⁻¹)).add
    (hΦ.const_mul ((2 * a * N * (p + 1))⁻¹))
  convert h using 1
  · funext v; simp only [Pi.add_apply, Pi.mul_apply]; ring
  simp only [Pi.mul_apply]
  rw [K.pow_eq (1) hX0 (show m + 1 = m + ((1 : ℤ) : 𝕜) by push_cast; ring),
    K.pow_eq (1) hQ0 (show p + 1 = p + ((1 : ℤ) : 𝕜) by push_cast; ring)]
  have hTT : t ^ (2 * N) = (t ^ N) ^ 2 := by rw [mul_comm, zpow_mul]; exact zpow_ofNat _ 2
  generalize P.pow (f * t) m = U, P.pow (a + c * t ^ (2 * N)) p = W
  simp only [zpow_one, hTT] at hQ0 ⊢
  generalize t ^ N = T, f ^ N = F at *
  generalize hq : a + c * T ^ 2 = q at hQ0 ⊢
  field_simp
  rw [← hq]
  ring

theorem rule34_nondegenerate_fractional_real : rule34_nondegenerate.HoldsF .real :=
  rubi1234r36Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rule34_nondegenerate_fractional_complex : rule34_nondegenerate.HoldsF .complex :=
  rubi1234r36Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex

end

end OSR.Rubi.S1_2_3_4

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.S1_2_3_4.rule29_fractional_complex : OSR.Rubi.S1_2_3_4.rule29.HoldsF .complex :=
  OSR.Calculus.CRule.HoldsF.complex_of (r := OSR.Rubi.S1_2_3_4.rule29_nondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.app2 .mul (.var "c") (.var "f")) (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "n")) (.var "p")) (.var "m")) (.int 1))) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.var "n") (.app2 .add (.app2 .mul (.int 2) (.var "p")) (.int 1)))) (.int 1))) (.int 0))]
    (by simp [OSR.Rubi.S1_2_3_4.rule29, OSR.Rubi.S1_2_3_4.rule29_nondegenerate]) (by
      intro env h
      have h0 := h (.eq (.var "n2") (.app2 .mul (.int 2) (.var "n"))) (by simp [OSR.Rubi.S1_2_3_4.rule29])
      have h1 := h (.ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0)) (by simp [OSR.Rubi.S1_2_3_4.rule29])
      have h2 := h (.int (.var "n")) (by simp [OSR.Rubi.S1_2_3_4.rule29])
      have h3 := h (.gt (.var "n") (.int 0)) (by simp [OSR.Rubi.S1_2_3_4.rule29])
      have h4 := h (.gt (.var "p") (.int 0)) (by simp [OSR.Rubi.S1_2_3_4.rule29])
      have h5 := h (.ne (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "n")) (.var "p")) (.var "m")) (.int 1)) (.int 0)) (by simp [OSR.Rubi.S1_2_3_4.rule29])
      have h6 := h (.ne (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.var "n") (.app2 .add (.app2 .mul (.int 2) (.var "p")) (.int 1)))) (.int 1)) (.int 0)) (by simp [OSR.Rubi.S1_2_3_4.rule29])
      have h7 := h (.int (.var "p")) (by simp [OSR.Rubi.S1_2_3_4.rule29])
      have h8 := h (.ne (.var "f") (.int 0)) (by simp [OSR.Rubi.S1_2_3_4.rule29])
      have h9 := h (.ne (.var "m") (.int 0)) (by simp [OSR.Rubi.S1_2_3_4.rule29])
      have h10 := h (.ne (.var "c") (.int 0)) (by simp [OSR.Rubi.S1_2_3_4.rule29])
      norm_num [OSR.FractionalPower.CondF, OSR.FractionalPower.DefinedF, OSR.FractionalPower.evalF, OSR.FractionalPower.PowerExt.real, OSR.FractionalPower.PowerExt.complex, Real.rpow_neg_one, Complex.cpow_neg_one, OSR.Interp.complex] at h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    OSR.Rubi.S1_2_3_4.rule29_nondegenerate_fractional_complex

theorem OSR.Rubi.S1_2_3_4.rule29_fractional_real : OSR.Rubi.S1_2_3_4.rule29.HoldsF .real :=
  OSR.Calculus.CRule.HoldsF.real_of (r := OSR.Rubi.S1_2_3_4.rule29_nondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.app2 .mul (.var "c") (.var "f")) (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "n")) (.var "p")) (.var "m")) (.int 1))) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.var "n") (.app2 .add (.app2 .mul (.int 2) (.var "p")) (.int 1)))) (.int 1))) (.int 0))]
    (by simp [OSR.Rubi.S1_2_3_4.rule29, OSR.Rubi.S1_2_3_4.rule29_nondegenerate]) (by
      intro env h
      have h0 := h (.eq (.var "n2") (.app2 .mul (.int 2) (.var "n"))) (by simp [OSR.Rubi.S1_2_3_4.rule29])
      have h1 := h (.ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0)) (by simp [OSR.Rubi.S1_2_3_4.rule29])
      have h2 := h (.int (.var "n")) (by simp [OSR.Rubi.S1_2_3_4.rule29])
      have h3 := h (.gt (.var "n") (.int 0)) (by simp [OSR.Rubi.S1_2_3_4.rule29])
      have h4 := h (.gt (.var "p") (.int 0)) (by simp [OSR.Rubi.S1_2_3_4.rule29])
      have h5 := h (.ne (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "n")) (.var "p")) (.var "m")) (.int 1)) (.int 0)) (by simp [OSR.Rubi.S1_2_3_4.rule29])
      have h6 := h (.ne (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.var "n") (.app2 .add (.app2 .mul (.int 2) (.var "p")) (.int 1)))) (.int 1)) (.int 0)) (by simp [OSR.Rubi.S1_2_3_4.rule29])
      have h7 := h (.int (.var "p")) (by simp [OSR.Rubi.S1_2_3_4.rule29])
      have h8 := h (.ne (.var "f") (.int 0)) (by simp [OSR.Rubi.S1_2_3_4.rule29])
      have h9 := h (.ne (.var "m") (.int 0)) (by simp [OSR.Rubi.S1_2_3_4.rule29])
      have h10 := h (.ne (.var "c") (.int 0)) (by simp [OSR.Rubi.S1_2_3_4.rule29])
      norm_num [OSR.FractionalPower.CondF, OSR.FractionalPower.DefinedF, OSR.FractionalPower.evalF, OSR.FractionalPower.PowerExt.real, OSR.FractionalPower.PowerExt.complex, Real.rpow_neg_one, Complex.cpow_neg_one, OSR.Interp.real] at h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    OSR.Rubi.S1_2_3_4.rule29_nondegenerate_fractional_real

theorem OSR.Rubi.S1_2_3_4.rule29_real : OSR.Rubi.S1_2_3_4.rule29.Holds .real :=
  OSR.Calculus.CRule.Holds.real_of (r := OSR.Rubi.S1_2_3_4.rule29_nondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.app2 .mul (.var "c") (.var "f")) (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "n")) (.var "p")) (.var "m")) (.int 1))) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.var "n") (.app2 .add (.app2 .mul (.int 2) (.var "p")) (.int 1)))) (.int 1))) (.int 0))]
    (by simp [OSR.Rubi.S1_2_3_4.rule29, OSR.Rubi.S1_2_3_4.rule29_nondegenerate]) (by
      intro env h
      have h0 := h (.eq (.var "n2") (.app2 .mul (.int 2) (.var "n"))) (by simp [OSR.Rubi.S1_2_3_4.rule29])
      have h1 := h (.ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0)) (by simp [OSR.Rubi.S1_2_3_4.rule29])
      have h2 := h (.int (.var "n")) (by simp [OSR.Rubi.S1_2_3_4.rule29])
      have h3 := h (.gt (.var "n") (.int 0)) (by simp [OSR.Rubi.S1_2_3_4.rule29])
      have h4 := h (.gt (.var "p") (.int 0)) (by simp [OSR.Rubi.S1_2_3_4.rule29])
      have h5 := h (.ne (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "n")) (.var "p")) (.var "m")) (.int 1)) (.int 0)) (by simp [OSR.Rubi.S1_2_3_4.rule29])
      have h6 := h (.ne (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.var "n") (.app2 .add (.app2 .mul (.int 2) (.var "p")) (.int 1)))) (.int 1)) (.int 0)) (by simp [OSR.Rubi.S1_2_3_4.rule29])
      have h7 := h (.int (.var "p")) (by simp [OSR.Rubi.S1_2_3_4.rule29])
      have h8 := h (.ne (.var "f") (.int 0)) (by simp [OSR.Rubi.S1_2_3_4.rule29])
      have h9 := h (.ne (.var "m") (.int 0)) (by simp [OSR.Rubi.S1_2_3_4.rule29])
      have h10 := h (.ne (.var "c") (.int 0)) (by simp [OSR.Rubi.S1_2_3_4.rule29])
      norm_num [OSR.Cond.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, OSR.Interp.real] at h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    OSR.Rubi.S1_2_3_4.rule29_nondegenerate_real

theorem OSR.Rubi.S1_2_3_4.rule30_fractional_complex : OSR.Rubi.S1_2_3_4.rule30.HoldsF .complex :=
  OSR.Calculus.CRule.HoldsF.complex_of (r := OSR.Rubi.S1_2_3_4.rule30_nondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.app2 .mul (.var "c") (.var "f")) (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "n")) (.var "p")) (.var "m")) (.int 1))) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.var "n") (.app2 .add (.app2 .mul (.int 2) (.var "p")) (.int 1)))) (.int 1))) (.int 0))]
    (by simp [OSR.Rubi.S1_2_3_4.rule30, OSR.Rubi.S1_2_3_4.rule30_nondegenerate]) (by
      intro env h
      have h0 := h (.eq (.var "n2") (.app2 .mul (.int 2) (.var "n"))) (by simp [OSR.Rubi.S1_2_3_4.rule30])
      have h1 := h (.int (.var "n")) (by simp [OSR.Rubi.S1_2_3_4.rule30])
      have h2 := h (.gt (.var "n") (.int 0)) (by simp [OSR.Rubi.S1_2_3_4.rule30])
      have h3 := h (.gt (.var "p") (.int 0)) (by simp [OSR.Rubi.S1_2_3_4.rule30])
      have h4 := h (.ne (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "n")) (.var "p")) (.var "m")) (.int 1)) (.int 0)) (by simp [OSR.Rubi.S1_2_3_4.rule30])
      have h5 := h (.ne (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.var "n") (.app2 .add (.app2 .mul (.int 2) (.var "p")) (.int 1)))) (.int 1)) (.int 0)) (by simp [OSR.Rubi.S1_2_3_4.rule30])
      have h6 := h (.int (.var "p")) (by simp [OSR.Rubi.S1_2_3_4.rule30])
      have h7 := h (.ne (.var "f") (.int 0)) (by simp [OSR.Rubi.S1_2_3_4.rule30])
      have h8 := h (.ne (.var "m") (.int 0)) (by simp [OSR.Rubi.S1_2_3_4.rule30])
      have h9 := h (.ne (.var "c") (.int 0)) (by simp [OSR.Rubi.S1_2_3_4.rule30])
      norm_num [OSR.FractionalPower.CondF, OSR.FractionalPower.DefinedF, OSR.FractionalPower.evalF, OSR.FractionalPower.PowerExt.real, OSR.FractionalPower.PowerExt.complex, Real.rpow_neg_one, Complex.cpow_neg_one, OSR.Interp.complex] at h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    OSR.Rubi.S1_2_3_4.rule30_nondegenerate_fractional_complex

theorem OSR.Rubi.S1_2_3_4.rule30_fractional_real : OSR.Rubi.S1_2_3_4.rule30.HoldsF .real :=
  OSR.Calculus.CRule.HoldsF.real_of (r := OSR.Rubi.S1_2_3_4.rule30_nondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.app2 .mul (.var "c") (.var "f")) (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "n")) (.var "p")) (.var "m")) (.int 1))) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.var "n") (.app2 .add (.app2 .mul (.int 2) (.var "p")) (.int 1)))) (.int 1))) (.int 0))]
    (by simp [OSR.Rubi.S1_2_3_4.rule30, OSR.Rubi.S1_2_3_4.rule30_nondegenerate]) (by
      intro env h
      have h0 := h (.eq (.var "n2") (.app2 .mul (.int 2) (.var "n"))) (by simp [OSR.Rubi.S1_2_3_4.rule30])
      have h1 := h (.int (.var "n")) (by simp [OSR.Rubi.S1_2_3_4.rule30])
      have h2 := h (.gt (.var "n") (.int 0)) (by simp [OSR.Rubi.S1_2_3_4.rule30])
      have h3 := h (.gt (.var "p") (.int 0)) (by simp [OSR.Rubi.S1_2_3_4.rule30])
      have h4 := h (.ne (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "n")) (.var "p")) (.var "m")) (.int 1)) (.int 0)) (by simp [OSR.Rubi.S1_2_3_4.rule30])
      have h5 := h (.ne (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.var "n") (.app2 .add (.app2 .mul (.int 2) (.var "p")) (.int 1)))) (.int 1)) (.int 0)) (by simp [OSR.Rubi.S1_2_3_4.rule30])
      have h6 := h (.int (.var "p")) (by simp [OSR.Rubi.S1_2_3_4.rule30])
      have h7 := h (.ne (.var "f") (.int 0)) (by simp [OSR.Rubi.S1_2_3_4.rule30])
      have h8 := h (.ne (.var "m") (.int 0)) (by simp [OSR.Rubi.S1_2_3_4.rule30])
      have h9 := h (.ne (.var "c") (.int 0)) (by simp [OSR.Rubi.S1_2_3_4.rule30])
      norm_num [OSR.FractionalPower.CondF, OSR.FractionalPower.DefinedF, OSR.FractionalPower.evalF, OSR.FractionalPower.PowerExt.real, OSR.FractionalPower.PowerExt.complex, Real.rpow_neg_one, Complex.cpow_neg_one, OSR.Interp.real] at h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    OSR.Rubi.S1_2_3_4.rule30_nondegenerate_fractional_real

theorem OSR.Rubi.S1_2_3_4.rule30_real : OSR.Rubi.S1_2_3_4.rule30.Holds .real :=
  OSR.Calculus.CRule.Holds.real_of (r := OSR.Rubi.S1_2_3_4.rule30_nondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.app2 .mul (.var "c") (.var "f")) (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "n")) (.var "p")) (.var "m")) (.int 1))) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.var "n") (.app2 .add (.app2 .mul (.int 2) (.var "p")) (.int 1)))) (.int 1))) (.int 0))]
    (by simp [OSR.Rubi.S1_2_3_4.rule30, OSR.Rubi.S1_2_3_4.rule30_nondegenerate]) (by
      intro env h
      have h0 := h (.eq (.var "n2") (.app2 .mul (.int 2) (.var "n"))) (by simp [OSR.Rubi.S1_2_3_4.rule30])
      have h1 := h (.int (.var "n")) (by simp [OSR.Rubi.S1_2_3_4.rule30])
      have h2 := h (.gt (.var "n") (.int 0)) (by simp [OSR.Rubi.S1_2_3_4.rule30])
      have h3 := h (.gt (.var "p") (.int 0)) (by simp [OSR.Rubi.S1_2_3_4.rule30])
      have h4 := h (.ne (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "n")) (.var "p")) (.var "m")) (.int 1)) (.int 0)) (by simp [OSR.Rubi.S1_2_3_4.rule30])
      have h5 := h (.ne (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.var "n") (.app2 .add (.app2 .mul (.int 2) (.var "p")) (.int 1)))) (.int 1)) (.int 0)) (by simp [OSR.Rubi.S1_2_3_4.rule30])
      have h6 := h (.int (.var "p")) (by simp [OSR.Rubi.S1_2_3_4.rule30])
      have h7 := h (.ne (.var "f") (.int 0)) (by simp [OSR.Rubi.S1_2_3_4.rule30])
      have h8 := h (.ne (.var "m") (.int 0)) (by simp [OSR.Rubi.S1_2_3_4.rule30])
      have h9 := h (.ne (.var "c") (.int 0)) (by simp [OSR.Rubi.S1_2_3_4.rule30])
      norm_num [OSR.Cond.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, OSR.Interp.real] at h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    OSR.Rubi.S1_2_3_4.rule30_nondegenerate_real

theorem OSR.Rubi.S1_2_3_4.rule32_complex : OSR.Rubi.S1_2_3_4.rule32.Holds .complex :=
  OSR.Calculus.CRule.Holds.complex_of (r := OSR.Rubi.S1_2_3_4.rule32_nondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "a")) (.var "c")) (.var "n")) (.app2 .add (.var "p") (.int 1))) (.int 0))]
    (by simp [OSR.Rubi.S1_2_3_4.rule32, OSR.Rubi.S1_2_3_4.rule32_nondegenerate]) (by
      intro env h
      have h0 := h (.eq (.var "n2") (.app2 .mul (.int 2) (.var "n"))) (by simp [OSR.Rubi.S1_2_3_4.rule32])
      have h1 := h (.int (.var "n")) (by simp [OSR.Rubi.S1_2_3_4.rule32])
      have h2 := h (.gt (.var "n") (.int 0)) (by simp [OSR.Rubi.S1_2_3_4.rule32])
      have h3 := h (.gt (.int (-1)) (.var "p")) (by simp [OSR.Rubi.S1_2_3_4.rule32])
      have h4 := h (.gt (.var "m") (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1)))) (by simp [OSR.Rubi.S1_2_3_4.rule32])
      have h5 := h (.int (.var "p")) (by simp [OSR.Rubi.S1_2_3_4.rule32])
      have h6 := h (.ne (.var "a") (.int 0)) (by simp [OSR.Rubi.S1_2_3_4.rule32])
      have h7 := h (.ne (.var "c") (.int 0)) (by simp [OSR.Rubi.S1_2_3_4.rule32])
      norm_num [OSR.Cond.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, OSR.Interp.complex] at h0 h1 h2 h3 h4 h5 h6 h7 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    OSR.Rubi.S1_2_3_4.rule32_nondegenerate_complex

theorem OSR.Rubi.S1_2_3_4.rule32_fractional_complex : OSR.Rubi.S1_2_3_4.rule32.HoldsF .complex :=
  OSR.Calculus.CRule.HoldsF.complex_of (r := OSR.Rubi.S1_2_3_4.rule32_nondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "a")) (.var "c")) (.var "n")) (.app2 .add (.var "p") (.int 1))) (.int 0))]
    (by simp [OSR.Rubi.S1_2_3_4.rule32, OSR.Rubi.S1_2_3_4.rule32_nondegenerate]) (by
      intro env h
      have h0 := h (.eq (.var "n2") (.app2 .mul (.int 2) (.var "n"))) (by simp [OSR.Rubi.S1_2_3_4.rule32])
      have h1 := h (.int (.var "n")) (by simp [OSR.Rubi.S1_2_3_4.rule32])
      have h2 := h (.gt (.var "n") (.int 0)) (by simp [OSR.Rubi.S1_2_3_4.rule32])
      have h3 := h (.gt (.int (-1)) (.var "p")) (by simp [OSR.Rubi.S1_2_3_4.rule32])
      have h4 := h (.gt (.var "m") (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1)))) (by simp [OSR.Rubi.S1_2_3_4.rule32])
      have h5 := h (.int (.var "p")) (by simp [OSR.Rubi.S1_2_3_4.rule32])
      have h6 := h (.ne (.var "a") (.int 0)) (by simp [OSR.Rubi.S1_2_3_4.rule32])
      have h7 := h (.ne (.var "c") (.int 0)) (by simp [OSR.Rubi.S1_2_3_4.rule32])
      norm_num [OSR.FractionalPower.CondF, OSR.FractionalPower.DefinedF, OSR.FractionalPower.evalF, OSR.FractionalPower.PowerExt.real, OSR.FractionalPower.PowerExt.complex, Real.rpow_neg_one, Complex.cpow_neg_one, OSR.Interp.complex] at h0 h1 h2 h3 h4 h5 h6 h7 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    OSR.Rubi.S1_2_3_4.rule32_nondegenerate_fractional_complex

theorem OSR.Rubi.S1_2_3_4.rule32_fractional_real : OSR.Rubi.S1_2_3_4.rule32.HoldsF .real :=
  OSR.Calculus.CRule.HoldsF.real_of (r := OSR.Rubi.S1_2_3_4.rule32_nondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "a")) (.var "c")) (.var "n")) (.app2 .add (.var "p") (.int 1))) (.int 0))]
    (by simp [OSR.Rubi.S1_2_3_4.rule32, OSR.Rubi.S1_2_3_4.rule32_nondegenerate]) (by
      intro env h
      have h0 := h (.eq (.var "n2") (.app2 .mul (.int 2) (.var "n"))) (by simp [OSR.Rubi.S1_2_3_4.rule32])
      have h1 := h (.int (.var "n")) (by simp [OSR.Rubi.S1_2_3_4.rule32])
      have h2 := h (.gt (.var "n") (.int 0)) (by simp [OSR.Rubi.S1_2_3_4.rule32])
      have h3 := h (.gt (.int (-1)) (.var "p")) (by simp [OSR.Rubi.S1_2_3_4.rule32])
      have h4 := h (.gt (.var "m") (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1)))) (by simp [OSR.Rubi.S1_2_3_4.rule32])
      have h5 := h (.int (.var "p")) (by simp [OSR.Rubi.S1_2_3_4.rule32])
      have h6 := h (.ne (.var "a") (.int 0)) (by simp [OSR.Rubi.S1_2_3_4.rule32])
      have h7 := h (.ne (.var "c") (.int 0)) (by simp [OSR.Rubi.S1_2_3_4.rule32])
      norm_num [OSR.FractionalPower.CondF, OSR.FractionalPower.DefinedF, OSR.FractionalPower.evalF, OSR.FractionalPower.PowerExt.real, OSR.FractionalPower.PowerExt.complex, Real.rpow_neg_one, Complex.cpow_neg_one, OSR.Interp.real] at h0 h1 h2 h3 h4 h5 h6 h7 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    OSR.Rubi.S1_2_3_4.rule32_nondegenerate_fractional_real

theorem OSR.Rubi.S1_2_3_4.rule32_real : OSR.Rubi.S1_2_3_4.rule32.Holds .real :=
  OSR.Calculus.CRule.Holds.real_of (r := OSR.Rubi.S1_2_3_4.rule32_nondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "a")) (.var "c")) (.var "n")) (.app2 .add (.var "p") (.int 1))) (.int 0))]
    (by simp [OSR.Rubi.S1_2_3_4.rule32, OSR.Rubi.S1_2_3_4.rule32_nondegenerate]) (by
      intro env h
      have h0 := h (.eq (.var "n2") (.app2 .mul (.int 2) (.var "n"))) (by simp [OSR.Rubi.S1_2_3_4.rule32])
      have h1 := h (.int (.var "n")) (by simp [OSR.Rubi.S1_2_3_4.rule32])
      have h2 := h (.gt (.var "n") (.int 0)) (by simp [OSR.Rubi.S1_2_3_4.rule32])
      have h3 := h (.gt (.int (-1)) (.var "p")) (by simp [OSR.Rubi.S1_2_3_4.rule32])
      have h4 := h (.gt (.var "m") (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1)))) (by simp [OSR.Rubi.S1_2_3_4.rule32])
      have h5 := h (.int (.var "p")) (by simp [OSR.Rubi.S1_2_3_4.rule32])
      have h6 := h (.ne (.var "a") (.int 0)) (by simp [OSR.Rubi.S1_2_3_4.rule32])
      have h7 := h (.ne (.var "c") (.int 0)) (by simp [OSR.Rubi.S1_2_3_4.rule32])
      norm_num [OSR.Cond.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, OSR.Interp.real] at h0 h1 h2 h3 h4 h5 h6 h7 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    OSR.Rubi.S1_2_3_4.rule32_nondegenerate_real

theorem OSR.Rubi.S1_2_3_4.rule33_fractional_complex : OSR.Rubi.S1_2_3_4.rule33.HoldsF .complex :=
  OSR.Calculus.CRule.HoldsF.complex_of (r := OSR.Rubi.S1_2_3_4.rule33_nondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.var "f")) (.var "n")) (.app2 .add (.var "p") (.int 1))) (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c")))) (.int 0))]
    (by simp [OSR.Rubi.S1_2_3_4.rule33, OSR.Rubi.S1_2_3_4.rule33_nondegenerate]) (by
      intro env h
      have h0 := h (.eq (.var "n2") (.app2 .mul (.int 2) (.var "n"))) (by simp [OSR.Rubi.S1_2_3_4.rule33])
      have h1 := h (.ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0)) (by simp [OSR.Rubi.S1_2_3_4.rule33])
      have h2 := h (.int (.var "n")) (by simp [OSR.Rubi.S1_2_3_4.rule33])
      have h3 := h (.gt (.var "n") (.int 0)) (by simp [OSR.Rubi.S1_2_3_4.rule33])
      have h4 := h (.gt (.int (-1)) (.var "p")) (by simp [OSR.Rubi.S1_2_3_4.rule33])
      have h5 := h (.int (.var "p")) (by simp [OSR.Rubi.S1_2_3_4.rule33])
      have h6 := h (.ne (.var "f") (.int 0)) (by simp [OSR.Rubi.S1_2_3_4.rule33])
      have h7 := h (.ne (.var "a") (.int 0)) (by simp [OSR.Rubi.S1_2_3_4.rule33])
      have h8 := h (.ne (.var "b") (.int 0)) (by simp [OSR.Rubi.S1_2_3_4.rule33])
      have h9 := h (.ne (.var "c") (.int 0)) (by simp [OSR.Rubi.S1_2_3_4.rule33])
      norm_num [OSR.FractionalPower.CondF, OSR.FractionalPower.DefinedF, OSR.FractionalPower.evalF, OSR.FractionalPower.PowerExt.real, OSR.FractionalPower.PowerExt.complex, Real.rpow_neg_one, Complex.cpow_neg_one, OSR.Interp.complex] at h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    OSR.Rubi.S1_2_3_4.rule33_nondegenerate_fractional_complex

theorem OSR.Rubi.S1_2_3_4.rule33_fractional_real : OSR.Rubi.S1_2_3_4.rule33.HoldsF .real :=
  OSR.Calculus.CRule.HoldsF.real_of (r := OSR.Rubi.S1_2_3_4.rule33_nondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.var "f")) (.var "n")) (.app2 .add (.var "p") (.int 1))) (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c")))) (.int 0))]
    (by simp [OSR.Rubi.S1_2_3_4.rule33, OSR.Rubi.S1_2_3_4.rule33_nondegenerate]) (by
      intro env h
      have h0 := h (.eq (.var "n2") (.app2 .mul (.int 2) (.var "n"))) (by simp [OSR.Rubi.S1_2_3_4.rule33])
      have h1 := h (.ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0)) (by simp [OSR.Rubi.S1_2_3_4.rule33])
      have h2 := h (.int (.var "n")) (by simp [OSR.Rubi.S1_2_3_4.rule33])
      have h3 := h (.gt (.var "n") (.int 0)) (by simp [OSR.Rubi.S1_2_3_4.rule33])
      have h4 := h (.gt (.int (-1)) (.var "p")) (by simp [OSR.Rubi.S1_2_3_4.rule33])
      have h5 := h (.int (.var "p")) (by simp [OSR.Rubi.S1_2_3_4.rule33])
      have h6 := h (.ne (.var "f") (.int 0)) (by simp [OSR.Rubi.S1_2_3_4.rule33])
      have h7 := h (.ne (.var "a") (.int 0)) (by simp [OSR.Rubi.S1_2_3_4.rule33])
      have h8 := h (.ne (.var "b") (.int 0)) (by simp [OSR.Rubi.S1_2_3_4.rule33])
      have h9 := h (.ne (.var "c") (.int 0)) (by simp [OSR.Rubi.S1_2_3_4.rule33])
      norm_num [OSR.FractionalPower.CondF, OSR.FractionalPower.DefinedF, OSR.FractionalPower.evalF, OSR.FractionalPower.PowerExt.real, OSR.FractionalPower.PowerExt.complex, Real.rpow_neg_one, Complex.cpow_neg_one, OSR.Interp.real] at h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    OSR.Rubi.S1_2_3_4.rule33_nondegenerate_fractional_real

theorem OSR.Rubi.S1_2_3_4.rule33_real : OSR.Rubi.S1_2_3_4.rule33.Holds .real :=
  OSR.Calculus.CRule.Holds.real_of (r := OSR.Rubi.S1_2_3_4.rule33_nondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.var "f")) (.var "n")) (.app2 .add (.var "p") (.int 1))) (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c")))) (.int 0))]
    (by simp [OSR.Rubi.S1_2_3_4.rule33, OSR.Rubi.S1_2_3_4.rule33_nondegenerate]) (by
      intro env h
      have h0 := h (.eq (.var "n2") (.app2 .mul (.int 2) (.var "n"))) (by simp [OSR.Rubi.S1_2_3_4.rule33])
      have h1 := h (.ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0)) (by simp [OSR.Rubi.S1_2_3_4.rule33])
      have h2 := h (.int (.var "n")) (by simp [OSR.Rubi.S1_2_3_4.rule33])
      have h3 := h (.gt (.var "n") (.int 0)) (by simp [OSR.Rubi.S1_2_3_4.rule33])
      have h4 := h (.gt (.int (-1)) (.var "p")) (by simp [OSR.Rubi.S1_2_3_4.rule33])
      have h5 := h (.int (.var "p")) (by simp [OSR.Rubi.S1_2_3_4.rule33])
      have h6 := h (.ne (.var "f") (.int 0)) (by simp [OSR.Rubi.S1_2_3_4.rule33])
      have h7 := h (.ne (.var "a") (.int 0)) (by simp [OSR.Rubi.S1_2_3_4.rule33])
      have h8 := h (.ne (.var "b") (.int 0)) (by simp [OSR.Rubi.S1_2_3_4.rule33])
      have h9 := h (.ne (.var "c") (.int 0)) (by simp [OSR.Rubi.S1_2_3_4.rule33])
      norm_num [OSR.Cond.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, OSR.Interp.real] at h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    OSR.Rubi.S1_2_3_4.rule33_nondegenerate_real

theorem OSR.Rubi.S1_2_3_4.rule34_fractional_complex : OSR.Rubi.S1_2_3_4.rule34.HoldsF .complex :=
  OSR.Calculus.CRule.HoldsF.complex_of (r := OSR.Rubi.S1_2_3_4.rule34_nondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "a")) (.var "f")) (.var "n")) (.app2 .add (.var "p") (.int 1))) (.int 0))]
    (by simp [OSR.Rubi.S1_2_3_4.rule34, OSR.Rubi.S1_2_3_4.rule34_nondegenerate]) (by
      intro env h
      have h0 := h (.eq (.var "n2") (.app2 .mul (.int 2) (.var "n"))) (by simp [OSR.Rubi.S1_2_3_4.rule34])
      have h1 := h (.int (.var "n")) (by simp [OSR.Rubi.S1_2_3_4.rule34])
      have h2 := h (.gt (.var "n") (.int 0)) (by simp [OSR.Rubi.S1_2_3_4.rule34])
      have h3 := h (.gt (.int (-1)) (.var "p")) (by simp [OSR.Rubi.S1_2_3_4.rule34])
      have h4 := h (.int (.var "p")) (by simp [OSR.Rubi.S1_2_3_4.rule34])
      have h5 := h (.ne (.var "f") (.int 0)) (by simp [OSR.Rubi.S1_2_3_4.rule34])
      have h6 := h (.ne (.var "a") (.int 0)) (by simp [OSR.Rubi.S1_2_3_4.rule34])
      norm_num [OSR.FractionalPower.CondF, OSR.FractionalPower.DefinedF, OSR.FractionalPower.evalF, OSR.FractionalPower.PowerExt.real, OSR.FractionalPower.PowerExt.complex, Real.rpow_neg_one, Complex.cpow_neg_one, OSR.Interp.complex] at h0 h1 h2 h3 h4 h5 h6 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    OSR.Rubi.S1_2_3_4.rule34_nondegenerate_fractional_complex

theorem OSR.Rubi.S1_2_3_4.rule34_fractional_real : OSR.Rubi.S1_2_3_4.rule34.HoldsF .real :=
  OSR.Calculus.CRule.HoldsF.real_of (r := OSR.Rubi.S1_2_3_4.rule34_nondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "a")) (.var "f")) (.var "n")) (.app2 .add (.var "p") (.int 1))) (.int 0))]
    (by simp [OSR.Rubi.S1_2_3_4.rule34, OSR.Rubi.S1_2_3_4.rule34_nondegenerate]) (by
      intro env h
      have h0 := h (.eq (.var "n2") (.app2 .mul (.int 2) (.var "n"))) (by simp [OSR.Rubi.S1_2_3_4.rule34])
      have h1 := h (.int (.var "n")) (by simp [OSR.Rubi.S1_2_3_4.rule34])
      have h2 := h (.gt (.var "n") (.int 0)) (by simp [OSR.Rubi.S1_2_3_4.rule34])
      have h3 := h (.gt (.int (-1)) (.var "p")) (by simp [OSR.Rubi.S1_2_3_4.rule34])
      have h4 := h (.int (.var "p")) (by simp [OSR.Rubi.S1_2_3_4.rule34])
      have h5 := h (.ne (.var "f") (.int 0)) (by simp [OSR.Rubi.S1_2_3_4.rule34])
      have h6 := h (.ne (.var "a") (.int 0)) (by simp [OSR.Rubi.S1_2_3_4.rule34])
      norm_num [OSR.FractionalPower.CondF, OSR.FractionalPower.DefinedF, OSR.FractionalPower.evalF, OSR.FractionalPower.PowerExt.real, OSR.FractionalPower.PowerExt.complex, Real.rpow_neg_one, Complex.cpow_neg_one, OSR.Interp.real] at h0 h1 h2 h3 h4 h5 h6 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    OSR.Rubi.S1_2_3_4.rule34_nondegenerate_fractional_real

theorem OSR.Rubi.S1_2_3_4.rule34_real : OSR.Rubi.S1_2_3_4.rule34.Holds .real :=
  OSR.Calculus.CRule.Holds.real_of (r := OSR.Rubi.S1_2_3_4.rule34_nondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "a")) (.var "f")) (.var "n")) (.app2 .add (.var "p") (.int 1))) (.int 0))]
    (by simp [OSR.Rubi.S1_2_3_4.rule34, OSR.Rubi.S1_2_3_4.rule34_nondegenerate]) (by
      intro env h
      have h0 := h (.eq (.var "n2") (.app2 .mul (.int 2) (.var "n"))) (by simp [OSR.Rubi.S1_2_3_4.rule34])
      have h1 := h (.int (.var "n")) (by simp [OSR.Rubi.S1_2_3_4.rule34])
      have h2 := h (.gt (.var "n") (.int 0)) (by simp [OSR.Rubi.S1_2_3_4.rule34])
      have h3 := h (.gt (.int (-1)) (.var "p")) (by simp [OSR.Rubi.S1_2_3_4.rule34])
      have h4 := h (.int (.var "p")) (by simp [OSR.Rubi.S1_2_3_4.rule34])
      have h5 := h (.ne (.var "f") (.int 0)) (by simp [OSR.Rubi.S1_2_3_4.rule34])
      have h6 := h (.ne (.var "a") (.int 0)) (by simp [OSR.Rubi.S1_2_3_4.rule34])
      norm_num [OSR.Cond.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, OSR.Interp.real] at h0 h1 h2 h3 h4 h5 h6 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    OSR.Rubi.S1_2_3_4.rule34_nondegenerate_real

theorem OSR.Rubi.S1_2_3_4.rule35_listRule37_fractional_complex : OSR.Rubi.S1_2_3_4.rule35_listRule37.HoldsF .complex :=
  OSR.Calculus.CRule.HoldsF.complex_of (r := OSR.Rubi.S1_2_3_4.rule35_nondegenerate) rfl [(.ne (.app2 .mul (.var "c") (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.var "n") (.app2 .add (.app2 .mul (.int 2) (.var "p")) (.int 1)))) (.int 1))) (.int 0))]
    (by simp [OSR.Rubi.S1_2_3_4.rule35_listRule37, OSR.Rubi.S1_2_3_4.rule35_nondegenerate]) (by
      intro env h
      have h0 := h (.eq (.var "n2") (.app2 .mul (.int 2) (.var "n"))) (by simp [OSR.Rubi.S1_2_3_4.rule35_listRule37])
      have h1 := h (.ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0)) (by simp [OSR.Rubi.S1_2_3_4.rule35_listRule37])
      have h2 := h (.int (.var "n")) (by simp [OSR.Rubi.S1_2_3_4.rule35_listRule37])
      have h3 := h (.gt (.var "n") (.int 0)) (by simp [OSR.Rubi.S1_2_3_4.rule35_listRule37])
      have h4 := h (.gt (.var "m") (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1)))) (by simp [OSR.Rubi.S1_2_3_4.rule35_listRule37])
      have h5 := h (.ne (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.var "n") (.app2 .add (.app2 .mul (.int 2) (.var "p")) (.int 1)))) (.int 1)) (.int 0)) (by simp [OSR.Rubi.S1_2_3_4.rule35_listRule37])
      have h6 := h (.int (.var "p")) (by simp [OSR.Rubi.S1_2_3_4.rule35_listRule37])
      have h7 := h (.ne (.var "m") (.int 0)) (by simp [OSR.Rubi.S1_2_3_4.rule35_listRule37])
      have h8 := h (.ne (.var "c") (.int 0)) (by simp [OSR.Rubi.S1_2_3_4.rule35_listRule37])
      have h9 := h (.ne (.var "p") (.int 0)) (by simp [OSR.Rubi.S1_2_3_4.rule35_listRule37])
      norm_num [OSR.FractionalPower.CondF, OSR.FractionalPower.DefinedF, OSR.FractionalPower.evalF, OSR.FractionalPower.PowerExt.real, OSR.FractionalPower.PowerExt.complex, Real.rpow_neg_one, Complex.cpow_neg_one, OSR.Interp.complex] at h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    OSR.Rubi.S1_2_3_4.rule35_nondegenerate_fractional_complex

theorem OSR.Rubi.S1_2_3_4.rule35_listRule37_fractional_real : OSR.Rubi.S1_2_3_4.rule35_listRule37.HoldsF .real :=
  OSR.Calculus.CRule.HoldsF.real_of (r := OSR.Rubi.S1_2_3_4.rule35_nondegenerate) rfl [(.ne (.app2 .mul (.var "c") (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.var "n") (.app2 .add (.app2 .mul (.int 2) (.var "p")) (.int 1)))) (.int 1))) (.int 0))]
    (by simp [OSR.Rubi.S1_2_3_4.rule35_listRule37, OSR.Rubi.S1_2_3_4.rule35_nondegenerate]) (by
      intro env h
      have h0 := h (.eq (.var "n2") (.app2 .mul (.int 2) (.var "n"))) (by simp [OSR.Rubi.S1_2_3_4.rule35_listRule37])
      have h1 := h (.ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0)) (by simp [OSR.Rubi.S1_2_3_4.rule35_listRule37])
      have h2 := h (.int (.var "n")) (by simp [OSR.Rubi.S1_2_3_4.rule35_listRule37])
      have h3 := h (.gt (.var "n") (.int 0)) (by simp [OSR.Rubi.S1_2_3_4.rule35_listRule37])
      have h4 := h (.gt (.var "m") (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1)))) (by simp [OSR.Rubi.S1_2_3_4.rule35_listRule37])
      have h5 := h (.ne (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.var "n") (.app2 .add (.app2 .mul (.int 2) (.var "p")) (.int 1)))) (.int 1)) (.int 0)) (by simp [OSR.Rubi.S1_2_3_4.rule35_listRule37])
      have h6 := h (.int (.var "p")) (by simp [OSR.Rubi.S1_2_3_4.rule35_listRule37])
      have h7 := h (.ne (.var "m") (.int 0)) (by simp [OSR.Rubi.S1_2_3_4.rule35_listRule37])
      have h8 := h (.ne (.var "c") (.int 0)) (by simp [OSR.Rubi.S1_2_3_4.rule35_listRule37])
      have h9 := h (.ne (.var "p") (.int 0)) (by simp [OSR.Rubi.S1_2_3_4.rule35_listRule37])
      norm_num [OSR.FractionalPower.CondF, OSR.FractionalPower.DefinedF, OSR.FractionalPower.evalF, OSR.FractionalPower.PowerExt.real, OSR.FractionalPower.PowerExt.complex, Real.rpow_neg_one, Complex.cpow_neg_one, OSR.Interp.real] at h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    OSR.Rubi.S1_2_3_4.rule35_nondegenerate_fractional_real

theorem OSR.Rubi.S1_2_3_4.rule35_listRule37_real : OSR.Rubi.S1_2_3_4.rule35_listRule37.Holds .real :=
  OSR.Calculus.CRule.Holds.real_of (r := OSR.Rubi.S1_2_3_4.rule35_nondegenerate) rfl [(.ne (.app2 .mul (.var "c") (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.var "n") (.app2 .add (.app2 .mul (.int 2) (.var "p")) (.int 1)))) (.int 1))) (.int 0))]
    (by simp [OSR.Rubi.S1_2_3_4.rule35_listRule37, OSR.Rubi.S1_2_3_4.rule35_nondegenerate]) (by
      intro env h
      have h0 := h (.eq (.var "n2") (.app2 .mul (.int 2) (.var "n"))) (by simp [OSR.Rubi.S1_2_3_4.rule35_listRule37])
      have h1 := h (.ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0)) (by simp [OSR.Rubi.S1_2_3_4.rule35_listRule37])
      have h2 := h (.int (.var "n")) (by simp [OSR.Rubi.S1_2_3_4.rule35_listRule37])
      have h3 := h (.gt (.var "n") (.int 0)) (by simp [OSR.Rubi.S1_2_3_4.rule35_listRule37])
      have h4 := h (.gt (.var "m") (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1)))) (by simp [OSR.Rubi.S1_2_3_4.rule35_listRule37])
      have h5 := h (.ne (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.var "n") (.app2 .add (.app2 .mul (.int 2) (.var "p")) (.int 1)))) (.int 1)) (.int 0)) (by simp [OSR.Rubi.S1_2_3_4.rule35_listRule37])
      have h6 := h (.int (.var "p")) (by simp [OSR.Rubi.S1_2_3_4.rule35_listRule37])
      have h7 := h (.ne (.var "m") (.int 0)) (by simp [OSR.Rubi.S1_2_3_4.rule35_listRule37])
      have h8 := h (.ne (.var "c") (.int 0)) (by simp [OSR.Rubi.S1_2_3_4.rule35_listRule37])
      have h9 := h (.ne (.var "p") (.int 0)) (by simp [OSR.Rubi.S1_2_3_4.rule35_listRule37])
      norm_num [OSR.Cond.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, OSR.Interp.real] at h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    OSR.Rubi.S1_2_3_4.rule35_nondegenerate_real

theorem OSR.Rubi.S1_2_3_4.rule36_listRule38_complex : OSR.Rubi.S1_2_3_4.rule36_listRule38.Holds .complex :=
  OSR.Calculus.CRule.Holds.complex_of (r := OSR.Rubi.S1_2_3_4.rule36_nondegenerate) rfl [(.ne (.app2 .mul (.var "c") (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.var "n") (.app2 .add (.app2 .mul (.int 2) (.var "p")) (.int 1)))) (.int 1))) (.int 0))]
    (by simp [OSR.Rubi.S1_2_3_4.rule36_listRule38, OSR.Rubi.S1_2_3_4.rule36_nondegenerate]) (by
      intro env h
      have h0 := h (.eq (.var "n2") (.app2 .mul (.int 2) (.var "n"))) (by simp [OSR.Rubi.S1_2_3_4.rule36_listRule38])
      have h1 := h (.int (.var "n")) (by simp [OSR.Rubi.S1_2_3_4.rule36_listRule38])
      have h2 := h (.gt (.var "n") (.int 0)) (by simp [OSR.Rubi.S1_2_3_4.rule36_listRule38])
      have h3 := h (.gt (.var "m") (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1)))) (by simp [OSR.Rubi.S1_2_3_4.rule36_listRule38])
      have h4 := h (.ne (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.var "n") (.app2 .add (.app2 .mul (.int 2) (.var "p")) (.int 1)))) (.int 1)) (.int 0)) (by simp [OSR.Rubi.S1_2_3_4.rule36_listRule38])
      have h5 := h (.int (.var "p")) (by simp [OSR.Rubi.S1_2_3_4.rule36_listRule38])
      have h6 := h (.ne (.var "m") (.int 0)) (by simp [OSR.Rubi.S1_2_3_4.rule36_listRule38])
      have h7 := h (.ne (.var "c") (.int 0)) (by simp [OSR.Rubi.S1_2_3_4.rule36_listRule38])
      have h8 := h (.ne (.var "p") (.int 0)) (by simp [OSR.Rubi.S1_2_3_4.rule36_listRule38])
      norm_num [OSR.Cond.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, OSR.Interp.complex] at h0 h1 h2 h3 h4 h5 h6 h7 h8 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    OSR.Rubi.S1_2_3_4.rule36_nondegenerate_complex

theorem OSR.Rubi.S1_2_3_4.rule36_listRule38_fractional_complex : OSR.Rubi.S1_2_3_4.rule36_listRule38.HoldsF .complex :=
  OSR.Calculus.CRule.HoldsF.complex_of (r := OSR.Rubi.S1_2_3_4.rule36_nondegenerate) rfl [(.ne (.app2 .mul (.var "c") (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.var "n") (.app2 .add (.app2 .mul (.int 2) (.var "p")) (.int 1)))) (.int 1))) (.int 0))]
    (by simp [OSR.Rubi.S1_2_3_4.rule36_listRule38, OSR.Rubi.S1_2_3_4.rule36_nondegenerate]) (by
      intro env h
      have h0 := h (.eq (.var "n2") (.app2 .mul (.int 2) (.var "n"))) (by simp [OSR.Rubi.S1_2_3_4.rule36_listRule38])
      have h1 := h (.int (.var "n")) (by simp [OSR.Rubi.S1_2_3_4.rule36_listRule38])
      have h2 := h (.gt (.var "n") (.int 0)) (by simp [OSR.Rubi.S1_2_3_4.rule36_listRule38])
      have h3 := h (.gt (.var "m") (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1)))) (by simp [OSR.Rubi.S1_2_3_4.rule36_listRule38])
      have h4 := h (.ne (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.var "n") (.app2 .add (.app2 .mul (.int 2) (.var "p")) (.int 1)))) (.int 1)) (.int 0)) (by simp [OSR.Rubi.S1_2_3_4.rule36_listRule38])
      have h5 := h (.int (.var "p")) (by simp [OSR.Rubi.S1_2_3_4.rule36_listRule38])
      have h6 := h (.ne (.var "m") (.int 0)) (by simp [OSR.Rubi.S1_2_3_4.rule36_listRule38])
      have h7 := h (.ne (.var "c") (.int 0)) (by simp [OSR.Rubi.S1_2_3_4.rule36_listRule38])
      have h8 := h (.ne (.var "p") (.int 0)) (by simp [OSR.Rubi.S1_2_3_4.rule36_listRule38])
      norm_num [OSR.FractionalPower.CondF, OSR.FractionalPower.DefinedF, OSR.FractionalPower.evalF, OSR.FractionalPower.PowerExt.real, OSR.FractionalPower.PowerExt.complex, Real.rpow_neg_one, Complex.cpow_neg_one, OSR.Interp.complex] at h0 h1 h2 h3 h4 h5 h6 h7 h8 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    OSR.Rubi.S1_2_3_4.rule36_nondegenerate_fractional_complex

theorem OSR.Rubi.S1_2_3_4.rule36_listRule38_fractional_real : OSR.Rubi.S1_2_3_4.rule36_listRule38.HoldsF .real :=
  OSR.Calculus.CRule.HoldsF.real_of (r := OSR.Rubi.S1_2_3_4.rule36_nondegenerate) rfl [(.ne (.app2 .mul (.var "c") (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.var "n") (.app2 .add (.app2 .mul (.int 2) (.var "p")) (.int 1)))) (.int 1))) (.int 0))]
    (by simp [OSR.Rubi.S1_2_3_4.rule36_listRule38, OSR.Rubi.S1_2_3_4.rule36_nondegenerate]) (by
      intro env h
      have h0 := h (.eq (.var "n2") (.app2 .mul (.int 2) (.var "n"))) (by simp [OSR.Rubi.S1_2_3_4.rule36_listRule38])
      have h1 := h (.int (.var "n")) (by simp [OSR.Rubi.S1_2_3_4.rule36_listRule38])
      have h2 := h (.gt (.var "n") (.int 0)) (by simp [OSR.Rubi.S1_2_3_4.rule36_listRule38])
      have h3 := h (.gt (.var "m") (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1)))) (by simp [OSR.Rubi.S1_2_3_4.rule36_listRule38])
      have h4 := h (.ne (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.var "n") (.app2 .add (.app2 .mul (.int 2) (.var "p")) (.int 1)))) (.int 1)) (.int 0)) (by simp [OSR.Rubi.S1_2_3_4.rule36_listRule38])
      have h5 := h (.int (.var "p")) (by simp [OSR.Rubi.S1_2_3_4.rule36_listRule38])
      have h6 := h (.ne (.var "m") (.int 0)) (by simp [OSR.Rubi.S1_2_3_4.rule36_listRule38])
      have h7 := h (.ne (.var "c") (.int 0)) (by simp [OSR.Rubi.S1_2_3_4.rule36_listRule38])
      have h8 := h (.ne (.var "p") (.int 0)) (by simp [OSR.Rubi.S1_2_3_4.rule36_listRule38])
      norm_num [OSR.FractionalPower.CondF, OSR.FractionalPower.DefinedF, OSR.FractionalPower.evalF, OSR.FractionalPower.PowerExt.real, OSR.FractionalPower.PowerExt.complex, Real.rpow_neg_one, Complex.cpow_neg_one, OSR.Interp.real] at h0 h1 h2 h3 h4 h5 h6 h7 h8 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    OSR.Rubi.S1_2_3_4.rule36_nondegenerate_fractional_real

theorem OSR.Rubi.S1_2_3_4.rule36_listRule38_real : OSR.Rubi.S1_2_3_4.rule36_listRule38.Holds .real :=
  OSR.Calculus.CRule.Holds.real_of (r := OSR.Rubi.S1_2_3_4.rule36_nondegenerate) rfl [(.ne (.app2 .mul (.var "c") (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.var "n") (.app2 .add (.app2 .mul (.int 2) (.var "p")) (.int 1)))) (.int 1))) (.int 0))]
    (by simp [OSR.Rubi.S1_2_3_4.rule36_listRule38, OSR.Rubi.S1_2_3_4.rule36_nondegenerate]) (by
      intro env h
      have h0 := h (.eq (.var "n2") (.app2 .mul (.int 2) (.var "n"))) (by simp [OSR.Rubi.S1_2_3_4.rule36_listRule38])
      have h1 := h (.int (.var "n")) (by simp [OSR.Rubi.S1_2_3_4.rule36_listRule38])
      have h2 := h (.gt (.var "n") (.int 0)) (by simp [OSR.Rubi.S1_2_3_4.rule36_listRule38])
      have h3 := h (.gt (.var "m") (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1)))) (by simp [OSR.Rubi.S1_2_3_4.rule36_listRule38])
      have h4 := h (.ne (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.var "n") (.app2 .add (.app2 .mul (.int 2) (.var "p")) (.int 1)))) (.int 1)) (.int 0)) (by simp [OSR.Rubi.S1_2_3_4.rule36_listRule38])
      have h5 := h (.int (.var "p")) (by simp [OSR.Rubi.S1_2_3_4.rule36_listRule38])
      have h6 := h (.ne (.var "m") (.int 0)) (by simp [OSR.Rubi.S1_2_3_4.rule36_listRule38])
      have h7 := h (.ne (.var "c") (.int 0)) (by simp [OSR.Rubi.S1_2_3_4.rule36_listRule38])
      have h8 := h (.ne (.var "p") (.int 0)) (by simp [OSR.Rubi.S1_2_3_4.rule36_listRule38])
      norm_num [OSR.Cond.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, OSR.Interp.real] at h0 h1 h2 h3 h4 h5 h6 h7 h8 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    OSR.Rubi.S1_2_3_4.rule36_nondegenerate_real

theorem OSR.Rubi.S1_2_3_4.rule37_fractional_complex : OSR.Rubi.S1_2_3_4.rule37.HoldsF .complex :=
  OSR.Calculus.CRule.HoldsF.complex_of (r := OSR.Rubi.S1_2_3_4.rule37_nondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "a") (.var "f")) (.app2 .add (.var "m") (.int 1))) (.int 0))]
    (by simp [OSR.Rubi.S1_2_3_4.rule37, OSR.Rubi.S1_2_3_4.rule37_nondegenerate]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0)) (by simp [OSR.Rubi.S1_2_3_4.rule37])
      have h1 := h (.gt (.int (-1)) (.var "m")) (by simp [OSR.Rubi.S1_2_3_4.rule37])
      have h2 := h (.ne (.var "f") (.int 0)) (by simp [OSR.Rubi.S1_2_3_4.rule37])
      have h3 := h (.ne (.var "a") (.int 0)) (by simp [OSR.Rubi.S1_2_3_4.rule37])
      norm_num [OSR.FractionalPower.CondF, OSR.FractionalPower.DefinedF, OSR.FractionalPower.evalF, OSR.FractionalPower.PowerExt.real, OSR.FractionalPower.PowerExt.complex, Real.rpow_neg_one, Complex.cpow_neg_one, OSR.Interp.complex] at h0 h1 h2 h3 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    OSR.Rubi.S1_2_3_4.rule37_nondegenerate_fractional_complex

theorem OSR.Rubi.S1_2_3_4.rule37_fractional_real : OSR.Rubi.S1_2_3_4.rule37.HoldsF .real :=
  OSR.Calculus.CRule.HoldsF.real_of (r := OSR.Rubi.S1_2_3_4.rule37_nondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "a") (.var "f")) (.app2 .add (.var "m") (.int 1))) (.int 0))]
    (by simp [OSR.Rubi.S1_2_3_4.rule37, OSR.Rubi.S1_2_3_4.rule37_nondegenerate]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0)) (by simp [OSR.Rubi.S1_2_3_4.rule37])
      have h1 := h (.gt (.int (-1)) (.var "m")) (by simp [OSR.Rubi.S1_2_3_4.rule37])
      have h2 := h (.ne (.var "f") (.int 0)) (by simp [OSR.Rubi.S1_2_3_4.rule37])
      have h3 := h (.ne (.var "a") (.int 0)) (by simp [OSR.Rubi.S1_2_3_4.rule37])
      norm_num [OSR.FractionalPower.CondF, OSR.FractionalPower.DefinedF, OSR.FractionalPower.evalF, OSR.FractionalPower.PowerExt.real, OSR.FractionalPower.PowerExt.complex, Real.rpow_neg_one, Complex.cpow_neg_one, OSR.Interp.real] at h0 h1 h2 h3 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    OSR.Rubi.S1_2_3_4.rule37_nondegenerate_fractional_real

theorem OSR.Rubi.S1_2_3_4.rule37_real : OSR.Rubi.S1_2_3_4.rule37.Holds .real :=
  OSR.Calculus.CRule.Holds.real_of (r := OSR.Rubi.S1_2_3_4.rule37_nondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "a") (.var "f")) (.app2 .add (.var "m") (.int 1))) (.int 0))]
    (by simp [OSR.Rubi.S1_2_3_4.rule37, OSR.Rubi.S1_2_3_4.rule37_nondegenerate]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0)) (by simp [OSR.Rubi.S1_2_3_4.rule37])
      have h1 := h (.gt (.int (-1)) (.var "m")) (by simp [OSR.Rubi.S1_2_3_4.rule37])
      have h2 := h (.ne (.var "f") (.int 0)) (by simp [OSR.Rubi.S1_2_3_4.rule37])
      have h3 := h (.ne (.var "a") (.int 0)) (by simp [OSR.Rubi.S1_2_3_4.rule37])
      norm_num [OSR.Cond.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, OSR.Interp.real] at h0 h1 h2 h3 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    OSR.Rubi.S1_2_3_4.rule37_nondegenerate_real

theorem OSR.Rubi.S1_2_3_4.rule38_complex : OSR.Rubi.S1_2_3_4.rule38.Holds .complex :=
  OSR.Calculus.CRule.Holds.complex_of (r := OSR.Rubi.S1_2_3_4.rule38_nondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "a") (.var "f")) (.app2 .add (.var "m") (.int 1))) (.int 0)), (.ne (.app2 .mul (.app2 .mul (.var "a") (.pow (.var "f") (.var "n"))) (.app2 .add (.var "m") (.int 1))) (.int 0))]
    (by simp [OSR.Rubi.S1_2_3_4.rule38, OSR.Rubi.S1_2_3_4.rule38_nondegenerate]) (by
      intro env h
      have h0 := h (.eq (.var "n2") (.app2 .mul (.int 2) (.var "n"))) (by simp [OSR.Rubi.S1_2_3_4.rule38])
      have h1 := h (.int (.var "n")) (by simp [OSR.Rubi.S1_2_3_4.rule38])
      have h2 := h (.gt (.var "n") (.int 0)) (by simp [OSR.Rubi.S1_2_3_4.rule38])
      have h3 := h (.gt (.int (-1)) (.var "m")) (by simp [OSR.Rubi.S1_2_3_4.rule38])
      have h4 := h (.ne (.var "f") (.int 0)) (by simp [OSR.Rubi.S1_2_3_4.rule38])
      have h5 := h (.ne (.var "a") (.int 0)) (by simp [OSR.Rubi.S1_2_3_4.rule38])
      obtain ⟨-, n1, h1⟩ := h1
      replace h1 := (OSR.intValue?_eq _ _).1 h1
      norm_num [OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, OSR.Interp.complex] at h1
      norm_num [OSR.Cond.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, OSR.Calculus.intValue?_intCast, OSR.Calculus.intValue?_intCast_add_one, OSR.Calculus.rpow_intCast_add_one, OSR.Calculus.cpow_intCast_add_one, OSR.Calculus.exists_intCast_add_one, OSR.Calculus.intValue?_ofNat_mul, OSR.Calculus.exists_ofNat_mul, OSR.Calculus.rpow_ofNat_mul, OSR.Calculus.cpow_ofNat_mul, Real.rpow_intCast, Complex.cpow_intCast, h1, OSR.Interp.complex] at h0 h2 h3 h4 h5 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact zpow_ne_zero _ (by assumption)
        | exact zpow_ne_zero _ (by norm_num)
        | exact ⟨_, rfl⟩
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    OSR.Rubi.S1_2_3_4.rule38_nondegenerate_complex

theorem OSR.Rubi.S1_2_3_4.rule38_fractional_complex : OSR.Rubi.S1_2_3_4.rule38.HoldsF .complex :=
  OSR.Calculus.CRule.HoldsF.complex_of (r := OSR.Rubi.S1_2_3_4.rule38_nondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "a") (.var "f")) (.app2 .add (.var "m") (.int 1))) (.int 0)), (.ne (.app2 .mul (.app2 .mul (.var "a") (.pow (.var "f") (.var "n"))) (.app2 .add (.var "m") (.int 1))) (.int 0))]
    (by simp [OSR.Rubi.S1_2_3_4.rule38, OSR.Rubi.S1_2_3_4.rule38_nondegenerate]) (by
      intro env h
      have h0 := h (.eq (.var "n2") (.app2 .mul (.int 2) (.var "n"))) (by simp [OSR.Rubi.S1_2_3_4.rule38])
      have h1 := h (.int (.var "n")) (by simp [OSR.Rubi.S1_2_3_4.rule38])
      have h2 := h (.gt (.var "n") (.int 0)) (by simp [OSR.Rubi.S1_2_3_4.rule38])
      have h3 := h (.gt (.int (-1)) (.var "m")) (by simp [OSR.Rubi.S1_2_3_4.rule38])
      have h4 := h (.ne (.var "f") (.int 0)) (by simp [OSR.Rubi.S1_2_3_4.rule38])
      have h5 := h (.ne (.var "a") (.int 0)) (by simp [OSR.Rubi.S1_2_3_4.rule38])
      obtain ⟨-, n1, h1⟩ := h1
      replace h1 := (OSR.intValue?_eq _ _).1 h1
      norm_num [OSR.FractionalPower.DefinedF, OSR.FractionalPower.evalF, OSR.FractionalPower.PowerExt.real, OSR.FractionalPower.PowerExt.complex, Real.rpow_neg_one, Complex.cpow_neg_one, OSR.Interp.complex] at h1
      norm_num [OSR.FractionalPower.CondF, OSR.FractionalPower.DefinedF, OSR.FractionalPower.evalF, OSR.FractionalPower.PowerExt.real, OSR.FractionalPower.PowerExt.complex, Real.rpow_neg_one, Complex.cpow_neg_one, OSR.Calculus.intValue?_intCast, OSR.Calculus.intValue?_intCast_add_one, OSR.Calculus.rpow_intCast_add_one, OSR.Calculus.cpow_intCast_add_one, OSR.Calculus.exists_intCast_add_one, OSR.Calculus.intValue?_ofNat_mul, OSR.Calculus.exists_ofNat_mul, OSR.Calculus.rpow_ofNat_mul, OSR.Calculus.cpow_ofNat_mul, Real.rpow_intCast, Complex.cpow_intCast, h1, OSR.Interp.complex] at h0 h2 h3 h4 h5 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact zpow_ne_zero _ (by assumption)
        | exact zpow_ne_zero _ (by norm_num)
        | exact ⟨_, rfl⟩
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    OSR.Rubi.S1_2_3_4.rule38_nondegenerate_fractional_complex

theorem OSR.Rubi.S1_2_3_4.rule38_fractional_real : OSR.Rubi.S1_2_3_4.rule38.HoldsF .real :=
  OSR.Calculus.CRule.HoldsF.real_of (r := OSR.Rubi.S1_2_3_4.rule38_nondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "a") (.var "f")) (.app2 .add (.var "m") (.int 1))) (.int 0)), (.ne (.app2 .mul (.app2 .mul (.var "a") (.pow (.var "f") (.var "n"))) (.app2 .add (.var "m") (.int 1))) (.int 0))]
    (by simp [OSR.Rubi.S1_2_3_4.rule38, OSR.Rubi.S1_2_3_4.rule38_nondegenerate]) (by
      intro env h
      have h0 := h (.eq (.var "n2") (.app2 .mul (.int 2) (.var "n"))) (by simp [OSR.Rubi.S1_2_3_4.rule38])
      have h1 := h (.int (.var "n")) (by simp [OSR.Rubi.S1_2_3_4.rule38])
      have h2 := h (.gt (.var "n") (.int 0)) (by simp [OSR.Rubi.S1_2_3_4.rule38])
      have h3 := h (.gt (.int (-1)) (.var "m")) (by simp [OSR.Rubi.S1_2_3_4.rule38])
      have h4 := h (.ne (.var "f") (.int 0)) (by simp [OSR.Rubi.S1_2_3_4.rule38])
      have h5 := h (.ne (.var "a") (.int 0)) (by simp [OSR.Rubi.S1_2_3_4.rule38])
      obtain ⟨-, n1, h1⟩ := h1
      replace h1 := (OSR.intValue?_eq _ _).1 h1
      norm_num [OSR.FractionalPower.DefinedF, OSR.FractionalPower.evalF, OSR.FractionalPower.PowerExt.real, OSR.FractionalPower.PowerExt.complex, Real.rpow_neg_one, Complex.cpow_neg_one, OSR.Interp.real] at h1
      norm_num [OSR.FractionalPower.CondF, OSR.FractionalPower.DefinedF, OSR.FractionalPower.evalF, OSR.FractionalPower.PowerExt.real, OSR.FractionalPower.PowerExt.complex, Real.rpow_neg_one, Complex.cpow_neg_one, OSR.Calculus.intValue?_intCast, OSR.Calculus.intValue?_intCast_add_one, OSR.Calculus.rpow_intCast_add_one, OSR.Calculus.cpow_intCast_add_one, OSR.Calculus.exists_intCast_add_one, OSR.Calculus.intValue?_ofNat_mul, OSR.Calculus.exists_ofNat_mul, OSR.Calculus.rpow_ofNat_mul, OSR.Calculus.cpow_ofNat_mul, Real.rpow_intCast, Complex.cpow_intCast, h1, OSR.Interp.real] at h0 h2 h3 h4 h5 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact zpow_ne_zero _ (by assumption)
        | exact zpow_ne_zero _ (by norm_num)
        | exact ⟨_, rfl⟩
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    OSR.Rubi.S1_2_3_4.rule38_nondegenerate_fractional_real

theorem OSR.Rubi.S1_2_3_4.rule38_real : OSR.Rubi.S1_2_3_4.rule38.Holds .real :=
  OSR.Calculus.CRule.Holds.real_of (r := OSR.Rubi.S1_2_3_4.rule38_nondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "a") (.var "f")) (.app2 .add (.var "m") (.int 1))) (.int 0)), (.ne (.app2 .mul (.app2 .mul (.var "a") (.pow (.var "f") (.var "n"))) (.app2 .add (.var "m") (.int 1))) (.int 0))]
    (by simp [OSR.Rubi.S1_2_3_4.rule38, OSR.Rubi.S1_2_3_4.rule38_nondegenerate]) (by
      intro env h
      have h0 := h (.eq (.var "n2") (.app2 .mul (.int 2) (.var "n"))) (by simp [OSR.Rubi.S1_2_3_4.rule38])
      have h1 := h (.int (.var "n")) (by simp [OSR.Rubi.S1_2_3_4.rule38])
      have h2 := h (.gt (.var "n") (.int 0)) (by simp [OSR.Rubi.S1_2_3_4.rule38])
      have h3 := h (.gt (.int (-1)) (.var "m")) (by simp [OSR.Rubi.S1_2_3_4.rule38])
      have h4 := h (.ne (.var "f") (.int 0)) (by simp [OSR.Rubi.S1_2_3_4.rule38])
      have h5 := h (.ne (.var "a") (.int 0)) (by simp [OSR.Rubi.S1_2_3_4.rule38])
      obtain ⟨-, n1, h1⟩ := h1
      replace h1 := (OSR.intValue?_eq _ _).1 h1
      norm_num [OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, OSR.Interp.real] at h1
      norm_num [OSR.Cond.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, OSR.Calculus.intValue?_intCast, OSR.Calculus.intValue?_intCast_add_one, OSR.Calculus.rpow_intCast_add_one, OSR.Calculus.cpow_intCast_add_one, OSR.Calculus.exists_intCast_add_one, OSR.Calculus.intValue?_ofNat_mul, OSR.Calculus.exists_ofNat_mul, OSR.Calculus.rpow_ofNat_mul, OSR.Calculus.cpow_ofNat_mul, Real.rpow_intCast, Complex.cpow_intCast, h1, OSR.Interp.real] at h0 h2 h3 h4 h5 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact zpow_ne_zero _ (by assumption)
        | exact zpow_ne_zero _ (by norm_num)
        | exact ⟨_, rfl⟩
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    OSR.Rubi.S1_2_3_4.rule38_nondegenerate_real

/-! ### Results that are linear combinations of integrals -/

namespace OSR.Rubi.S1_2_3_4

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit OSR.Rubi.Stated.Common
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule45_linear [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule45.conditions rule45.body rule45.result rule45.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule45, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, true_and, and_true,
    Bool.and_false, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsEmpty.forall_iff] at hc hF ⊢
  generalize env "f" = f, env "m" = m, env "d" = d, env "e" = e, env "n" = n, env "q" = q,
      env "a" = a, env "b" = b, env "c" = c, env "n2" = n2 at *
  obtain ⟨rfl, H1, ⟨k1, rfl⟩, Hg1, ⟨k2, rfl⟩, ⟨k3, rfl⟩, H2, H3, H4, H5, H6, H7, H8, H9⟩ := hc
  obtain ⟨⟨H10, H11, H12⟩, ⟨H13, H14⟩, H15⟩ := hF
  exact ⟨⟨⟨H10, H11, H12⟩, ⟨H11, H14⟩, H15⟩, rfl⟩

theorem rule45_fractional_real : rule45.HoldsF .real := rule45_linear Laws.real

theorem rule45_fractional_complex : rule45.HoldsF .complex := rule45_linear Laws.complex

theorem rule46_linear [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule46.conditions rule46.body rule46.result rule46.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule46, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, true_and, and_true,
    Bool.and_false, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_ofNat, Int.cast_zero] at hc hF ⊢
  generalize env "f" = f, env "m" = m, env "d" = d, env "e" = e, env "n" = n, env "q" = q,
      env "a" = a, env "c" = c, env "n2" = n2 at *
  obtain ⟨rfl, ⟨k1, rfl⟩, Hg1, ⟨k2, rfl⟩, ⟨k3, rfl⟩, H1, H2, H3, H4, H5, H6, H7⟩ := hc
  obtain ⟨⟨H8, H9, H10⟩, H11, H12⟩ := hF
  exact ⟨⟨⟨H8, H9, H10⟩, H11, H12⟩, rfl⟩

theorem rule46_fractional_real : rule46.HoldsF .real := rule46_linear Laws.real

theorem rule46_fractional_complex : rule46.HoldsF .complex := rule46_linear Laws.complex

theorem rule49_linear [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule49.conditions rule49.body rule49.result rule49.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule49, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff] at hc hF ⊢
  generalize env "f" = f, env "m" = m, env "d" = d, env "e" = e, env "n" = n, env "q" = q,
      env "a" = a, env "b" = b, env "c" = c, env "n2" = n2 at *
  obtain ⟨rfl, H1, ⟨k1, rfl⟩, Hg1, -, Hg2, -, H2, H3, H4, H5, H6, H7⟩ := hc
  obtain ⟨⟨H8, H9, H10⟩, ⟨H11, H12⟩, H13⟩ := hF
  have hp1 := L.int_pow (v := x) (e := (k1 : 𝕜)) (r := x ^ k1) k1 (L.pow.ne_zero _ _ H11)
      (by ring) (rfl)
  have hz1 : x ^ (2 * k1) = (x ^ k1) ^ 2 := zpow_shift (n := k1) (L.pow.ne_zero _ _ H9) 2 0 (by ring) (by simp only [zpow_ofNat, pow_zero, mul_one])
  have hp2 := L.int_pow (v := x) (e := 2 * (k1 : 𝕜)) (r := (x ^ k1) ^ 2) (2
      * k1) (L.pow.ne_zero _ _ H12)
      (by push_cast; ring) (hz1)
  have hz2 : f ^ (2 * k1) = (f ^ k1) ^ 2 := zpow_shift (n := k1) H2 2 0 (by ring) (by simp only [zpow_ofNat, pow_zero, mul_one])
  have hp3 := L.int_pow (v := f) (e := 2 * (k1 : 𝕜)) (r := (f ^ k1) ^ 2) (2 * k1) (H2)
      (by push_cast; ring) (hz2)
  have hz3 : f ^ (-(2 * k1)) = ((f ^ k1) ^ 2)⁻¹ := zpow_shift (n := k1) H2 (-2) 0 (by ring) (by simp only [zpow_neg, zpow_ofNat, pow_zero, mul_one])
  have hz4 : x ^ (-(2 * k1)) = ((x ^ k1) ^ 2)⁻¹ := zpow_shift (n := k1) (L.pow.ne_zero _ _ H9) (-2) 0 (by ring) (by simp only [zpow_neg, zpow_ofNat, pow_zero, mul_one])
  have hb1 : (f * x) ^ (-(2 * k1)) = ((f ^ k1) ^ 2)⁻¹ * ((x ^ k1) ^ 2)⁻¹ := by
    rw [show f * x = f * x by ring, mul_zpow, hz3, hz4]
  have hp4 := L.shift (v := f * x) (e := m + -1 * 2 * (k1 : 𝕜)) (r := P.pow (f * x) m
      * (((f ^ k1) ^ 2)⁻¹ * ((x ^ k1) ^ 2)⁻¹)) 1 (-(2 * k1)) H8 rfl
      (by push_cast; ring) (by rw [hb1]; simp only [zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2] at H10 H13 ⊢
  have hp5 := L.shift (v := d + e * x ^ k1) (e := q + -1 * 1) (r := P.pow (d + e * x ^ k1) q
      * (d + e * x ^ k1)⁻¹) 1 (-1) H10 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp5.2]
  refine ⟨⟨⟨⟨hp4.1, hp1.1⟩, hp1.1, hp5.1⟩, ⟨⟨hp4.1, hp1.1, hp5.1⟩, hp1.1⟩, ⟨hp1.1, hp2.1⟩, H13⟩,
      ⟨⟨hp3.1, pow_ne_zero _ (H7)⟩, hp3.1, pow_ne_zero _ (H7)⟩, ?_⟩
  have hx1 : f ^ k1 ≠ 0 := (zpow_ne_zero k1 H2)
  have hx2 : x ^ k1 ≠ 0 := (zpow_ne_zero k1 (L.pow.ne_zero _ _ H9))
  have hx3 : d + e * x ^ k1 ≠ 0 := (L.pow.ne_zero _ _ H10)
  generalize P.pow (f * x) m = X1 at *
  generalize x ^ k1 = X2 at *
  generalize f ^ k1 = X3 at *
  generalize P.pow (d + e * X2) q = X4 at *
  generalize eD1 : d + e * X2 = D1 at *
  generalize eD2 : a + b * X2 + c * X2 ^ 2 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rule49_fractional_real : rule49.HoldsF .real := rule49_linear Laws.real

theorem rule49_fractional_complex : rule49.HoldsF .complex := rule49_linear Laws.complex

theorem rule50_linear [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule50.conditions rule50.body rule50.result rule50.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule50, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero] at hc hF ⊢
  generalize env "f" = f, env "m" = m, env "d" = d, env "e" = e, env "n" = n, env "q" = q,
      env "a" = a, env "c" = c, env "n2" = n2 at *
  obtain ⟨rfl, ⟨k1, rfl⟩, Hg1, -, -, H1, H2, H3, H4, H5⟩ := hc
  obtain ⟨⟨H6, H7, H8⟩, H9, H10⟩ := hF
  have hp1 := L.int_pow (v := x) (e := (k1 : 𝕜)) (r := x ^ k1) k1 (L.pow.ne_zero _ _ H7)
      (by ring) (rfl)
  have hz1 : x ^ (2 * k1) = (x ^ k1) ^ 2 := zpow_shift (n := k1) (L.pow.ne_zero _ _ H7) 2 0 (by ring) (by simp only [zpow_ofNat, pow_zero, mul_one])
  have hp2 := L.int_pow (v := x) (e := 2 * (k1 : 𝕜)) (r := (x ^ k1) ^ 2) (2
      * k1) (L.pow.ne_zero _ _ H9)
      (by push_cast; ring) (hz1)
  have hz2 : f ^ (2 * k1) = (f ^ k1) ^ 2 := zpow_shift (n := k1) H1 2 0 (by ring) (by simp only [zpow_ofNat, pow_zero, mul_one])
  have hp3 := L.int_pow (v := f) (e := 2 * (k1 : 𝕜)) (r := (f ^ k1) ^ 2) (2 * k1) (H1)
      (by push_cast; ring) (hz2)
  have hz3 : f ^ (-(2 * k1)) = ((f ^ k1) ^ 2)⁻¹ := zpow_shift (n := k1) H1 (-2) 0 (by ring) (by simp only [zpow_neg, zpow_ofNat, pow_zero, mul_one])
  have hz4 : x ^ (-(2 * k1)) = ((x ^ k1) ^ 2)⁻¹ := zpow_shift (n := k1) (L.pow.ne_zero _ _ H7) (-2) 0 (by ring) (by simp only [zpow_neg, zpow_ofNat, pow_zero, mul_one])
  have hb1 : (f * x) ^ (-(2 * k1)) = ((f ^ k1) ^ 2)⁻¹ * ((x ^ k1) ^ 2)⁻¹ := by
    rw [show f * x = f * x by ring, mul_zpow, hz3, hz4]
  have hp4 := L.shift (v := f * x) (e := m + -1 * 2 * (k1 : 𝕜)) (r := P.pow (f * x) m
      * (((f ^ k1) ^ 2)⁻¹ * ((x ^ k1) ^ 2)⁻¹)) 1 (-(2 * k1)) H6 rfl
      (by push_cast; ring) (by rw [hb1]; simp only [zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2] at H8 H10 ⊢
  refine ⟨⟨⟨hp4.1, hp1.1, H8⟩, ⟨hp4.1, hp1.1, H8⟩, hp2.1, H10⟩, ⟨⟨hp3.1, H5⟩, hp3.1, H5⟩, ?_⟩
  have hx1 : f ^ k1 ≠ 0 := (zpow_ne_zero k1 H1)
  have hx2 : x ^ k1 ≠ 0 := (zpow_ne_zero k1 (L.pow.ne_zero _ _ H7))
  generalize P.pow (f * x) m = X1 at *
  generalize x ^ k1 = X2 at *
  generalize f ^ k1 = X3 at *
  generalize P.pow (d + e * X2) q = X4 at *
  generalize eD1 : a + c * X2 ^ 2 = D1 at *
  field_simp
  subst eD1
  ring

theorem rule50_fractional_real : rule50.HoldsF .real := rule50_linear Laws.real

theorem rule50_fractional_complex : rule50.HoldsF .complex := rule50_linear Laws.complex

theorem rule40_linear [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule40.conditions rule40.body rule40.result rule40.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule40, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, OfNat.ofNat_ne_zero] at hc hF ⊢
  generalize env "f" = f, env "m" = m, env "d" = d, env "e" = e, env "n" = n, env "a" = a,
      env "c" = c, env "n2" = n2 at *
  obtain ⟨rfl, Hg1, ⟨k1, rfl⟩, ⟨k2, hi1⟩, Hg2, -, ⟨H1, Hg3⟩, H2, H3, H4, H5, H6, H7, H8⟩ := hc
  obtain rfl : n = 2 * (k2 : 𝕜) := by linear_combination 2 * hi1
  obtain ⟨⟨H9, H10⟩, H11, H12⟩ := hF
  have hp1 := L.int_pow (v := f * x) (e := (k1 : 𝕜)) (r := f ^ k1
      * x ^ k1) k1 (L.pow.ne_zero _ _ H9)
      (by ring) (by
      rw [show f * x = f * x by ring, mul_zpow])
  have hz1 : x ^ (2 * k2) = (x ^ k2) ^ 2 := zpow_shift (n := k2) (L.pow.ne_zero _ _ H10) 2 0 (by ring) (by simp only [zpow_ofNat, pow_zero, mul_one])
  have hp2 := L.int_pow (v := x) (e := 2 * (k2 : 𝕜)) (r := (x ^ k2) ^ 2) (2
      * k2) (L.pow.ne_zero _ _ H10)
      (by push_cast; ring) (hz1)
  have hz2 : x ^ (4 * k2) = (x ^ k2) ^ 4 := zpow_shift (n := k2) (L.pow.ne_zero _ _ H10) 4 0 (by ring) (by simp only [zpow_ofNat, pow_zero, mul_one])
  have hp3 := L.int_pow (v := x) (e := 2 * (2 * (k2 : 𝕜))) (r := (x ^ k2) ^ 4) (4
      * k2) (L.pow.ne_zero _ _ H11)
      (by push_cast; ring) (hz2)
  have hp4 := L.int_pow (v := x) (e := 2 * (k2 : 𝕜)
      * 2⁻¹) (r := x ^ k2) k2 ((L.pow.ne_zero _ _ H10))
      (by ring) (rfl)
  simp only [hp1.2, hp2.2, hp3.2, hp4.2] at H12 ⊢
  have hn1 : (x ^ k2) ^ 4 * c + a ≠ 0 := fun h => H12 (by linear_combination h)
  have hn2 : c * ((x ^ k2) ^ 4 * c + a) ≠ 0 := by
    rw [show c * ((x ^ k2) ^ 4 * c + a) = c * ((x ^ k2) ^ 4 * c + a) by ring]
    exact mul_ne_zero (H8) (hn1)
  have hn3 : (x ^ k2) ^ 2 * c - x ^ k2 * I.root (2 * c * I.root (a * c) 2) 2 + I.root (a
      * c) 2 ≠ 0 := fun h => hn2 (by
    linear_combination ((x ^ k2) ^ 2 * c + x ^ k2 * I.root (2 * c * I.root (a
        * c) 2) 2 + I.root (a * c) 2) * h + (x ^ k2) ^ 2
        * L.root_sq _ (L.root_of_nonneg _ Hg3) + -1 * L.root_sq _ ((L.root_of_pos _ Hg1).1))
  have hn4 : I.root (a * c) 2 + -1 * I.root (2 * c * I.root (a * c) 2) 2 * x ^ k2 + c
      * (x ^ k2) ^ 2 ≠ 0 := fun h => hn3 (by linear_combination h)
  have hn5 : (x ^ k2) ^ 2 * c + x ^ k2 * I.root (2 * c * I.root (a * c) 2) 2 + I.root (a
      * c) 2 ≠ 0 := fun h => hn2 (by
    linear_combination ((x ^ k2) ^ 2 * c - x ^ k2 * I.root (2 * c * I.root (a
        * c) 2) 2 + I.root (a * c) 2) * h + (x ^ k2) ^ 2
        * L.root_sq _ (L.root_of_nonneg _ Hg3) + -1 * L.root_sq _ ((L.root_of_pos _ Hg1).1))
  have hn6 : I.root (a * c) 2 + I.root (2 * c * I.root (a * c) 2) 2 * x ^ k2 + c
      * (x ^ k2) ^ 2 ≠ 0 := fun h => hn5 (by linear_combination h)
  have hn7 : -(a * c) ≠ 0 := by
    rw [show -(a * c) = (-1) * a * c by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (H7)) (H8)
  have hn8 : I.root (a * c) 2 ≠ 0 := fun h => hn7 (by
    linear_combination -I.root (a * c) 2 * h + 1 * L.root_sq _ ((L.root_of_pos _ Hg1).1))
  have hn9 : 2 * c * I.root (a * c) 2 ≠ 0 := by
    rw [show 2 * c * I.root (a * c) 2 = 2 * c * I.root (a * c) 2 by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (H8)) (hn8)
  have hn10 : 2 * I.root (a * c) 2 * I.root (2 * c * I.root (a * c) 2) 2 ≠ 0 := by
    rw [show 2 * I.root (a * c) 2 * I.root (2 * c * I.root (a * c) 2) 2 = 2 * I.root (2 * c
        * I.root (a * c) 2) 2 * I.root (a * c) 2 by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) ((L.root_ne (L.root_of_nonneg _ Hg3) hn9))) (hn8)
  refine ⟨⟨⟨⟨hp1.1, ⟨(L.root_of_pos _ Hg1).1, (L.root_of_nonneg _ Hg3)⟩, (L.root_of_pos _ Hg1).1,
      hp4.1⟩, ⟨⟨(L.root_of_pos _ Hg1).1, ⟨(L.root_of_pos _ Hg1).1, (L.root_of_nonneg _ Hg3)⟩,
      hp4.1⟩, hp2.1⟩, hn4⟩, ⟨hp1.1, ⟨(L.root_of_pos _ Hg1).1, (L.root_of_nonneg _ Hg3)⟩,
      (L.root_of_pos _ Hg1).1, hp4.1⟩, ⟨⟨(L.root_of_pos _ Hg1).1, ⟨(L.root_of_pos _ Hg1).1,
      (L.root_of_nonneg _ Hg3)⟩, hp4.1⟩, hp2.1⟩, hn6⟩, ⟨⟨⟨(L.root_of_pos _ Hg1).1,
      (L.root_of_pos _ Hg1).1, (L.root_of_nonneg _ Hg3)⟩, hn10⟩, ⟨(L.root_of_pos _ Hg1).1,
      (L.root_of_pos _ Hg1).1, (L.root_of_nonneg _ Hg3)⟩, hn10⟩, ?_⟩
  have hx1 : f ^ k1 ≠ 0 := (zpow_ne_zero k1 H2)
  have hx2 : x ^ k1 ≠ 0 := (zpow_ne_zero k1 (L.pow.ne_zero _ _ H10))
  have hx3 : x ^ k2 ≠ 0 := (zpow_ne_zero k2 (L.pow.ne_zero _ _ H10))
  have hx4 : I.root (2 * c * I.root (a * c) 2) 2 ≠ 0 := (L.root_ne (L.root_of_nonneg _ Hg3) hn9)
  have hs1 := L.root_sq _ ((L.root_of_pos _ Hg1).1)
  have hd1 : c ≠ 0 := H8
  have hs2 := L.root_sq _ (L.root_of_nonneg _ Hg3)
  have hn11 : (2 * I.root (a * c) 2) ≠ 0 := by
    rw [show (2 * I.root (a * c) 2) = 2 * I.root (a * c) 2 by ring]
    exact mul_ne_zero (by norm_num) (hn8)
  have hd2 : (2 * I.root (a * c) 2) ≠ 0 := hn11
  generalize f ^ k1 = X1 at *
  generalize x ^ k1 = X2 at *
  generalize x ^ k2 = X3 at *
  generalize I.root (a * c) 2 = X4 at *
  generalize I.root (2 * c * X4) 2 = X5 at *
  obtain rfl : a = X4 ^ 2 / c := (eq_div_iff hd1).2 (by linear_combination -hs1)
  have hv_hs1 := (div_ne_zero_iff.1 H7).1
  obtain rfl : c = X5 ^ 2 / (2 * X4) := (eq_div_iff hd2).2 (by linear_combination -hs2)
  have hv_hs2 := (div_ne_zero_iff.1 H8).1
  generalize eD1 : X4 + -1 * X5 * X3 + X5 ^ 2 / (2 * X4) * X3 ^ 2 = D1 at *
  generalize eD2 : X4 + X5 * X3 + X5 ^ 2 / (2 * X4) * X3 ^ 2 = D2 at *
  generalize eD3 : X4 ^ 2 / (X5 ^ 2 / (2 * X4)) + X5 ^ 2 / (2 * X4) * X3 ^ 4 = D3 at *
  field_simp
  subst eD1 eD2 eD3
  field_simp
  ring

theorem rule40_fractional_real : rule40.HoldsF .real := rule40_linear Laws.real

theorem rule40_fractional_complex : rule40.HoldsF .complex := rule40_linear Laws.complex

theorem rule42_linear [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule42.conditions rule42.body rule42.result rule42.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule42, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, OfNat.ofNat_ne_zero] at hc hF ⊢
  generalize env "f" = f, env "m" = m, env "d" = d, env "e" = e, env "n" = n, env "a" = a,
      env "c" = c, env "n2" = n2 at *
  obtain ⟨rfl, ⟨k1, hi1⟩, -, Hg1, ⟨H1, Hg2⟩, H2, H3, H4, H5, H6, H7, H8⟩ := hc
  obtain rfl : n = 2 * (k1 : 𝕜) := by linear_combination 2 * hi1
  obtain ⟨⟨H9, H10⟩, H11, H12⟩ := hF
  have hz1 : x ^ (2 * k1) = (x ^ k1) ^ 2 := zpow_shift (n := k1) (L.pow.ne_zero _ _ H10) 2 0 (by ring) (by simp only [zpow_ofNat, pow_zero, mul_one])
  have hp1 := L.int_pow (v := x) (e := 2 * (k1 : 𝕜)) (r := (x ^ k1) ^ 2) (2
      * k1) (L.pow.ne_zero _ _ H10)
      (by push_cast; ring) (hz1)
  have hz2 : x ^ (4 * k1) = (x ^ k1) ^ 4 := zpow_shift (n := k1) (L.pow.ne_zero _ _ H10) 4 0 (by ring) (by simp only [zpow_ofNat, pow_zero, mul_one])
  have hp2 := L.int_pow (v := x) (e := 2 * (2 * (k1 : 𝕜))) (r := (x ^ k1) ^ 4) (4
      * k1) (L.pow.ne_zero _ _ H11)
      (by push_cast; ring) (hz2)
  have hp3 := L.int_pow (v := x) (e := 2 * (k1 : 𝕜)
      * 2⁻¹) (r := x ^ k1) k1 ((L.pow.ne_zero _ _ H10))
      (by ring) (rfl)
  simp only [hp1.2, hp2.2, hp3.2] at H12 ⊢
  have hn1 : (x ^ k1) ^ 4 * c + a ≠ 0 := fun h => H12 (by linear_combination h)
  have hn2 : c * ((x ^ k1) ^ 4 * c + a) ≠ 0 := by
    rw [show c * ((x ^ k1) ^ 4 * c + a) = c * ((x ^ k1) ^ 4 * c + a) by ring]
    exact mul_ne_zero (H8) (hn1)
  have hn3 : (x ^ k1) ^ 2 * c - x ^ k1 * I.root (2 * c * I.root (a * c) 2) 2 + I.root (a
      * c) 2 ≠ 0 := fun h => hn2 (by
    linear_combination ((x ^ k1) ^ 2 * c + x ^ k1 * I.root (2 * c * I.root (a
        * c) 2) 2 + I.root (a * c) 2) * h + (x ^ k1) ^ 2
        * L.root_sq _ (L.root_of_nonneg _ Hg2) + -1 * L.root_sq _ ((L.root_of_pos _ Hg1).1))
  have hn4 : I.root (a * c) 2 + -1 * I.root (2 * c * I.root (a * c) 2) 2 * x ^ k1 + c
      * (x ^ k1) ^ 2 ≠ 0 := fun h => hn3 (by linear_combination h)
  have hn5 : (x ^ k1) ^ 2 * c + x ^ k1 * I.root (2 * c * I.root (a * c) 2) 2 + I.root (a
      * c) 2 ≠ 0 := fun h => hn2 (by
    linear_combination ((x ^ k1) ^ 2 * c - x ^ k1 * I.root (2 * c * I.root (a
        * c) 2) 2 + I.root (a * c) 2) * h + (x ^ k1) ^ 2
        * L.root_sq _ (L.root_of_nonneg _ Hg2) + -1 * L.root_sq _ ((L.root_of_pos _ Hg1).1))
  have hn6 : I.root (a * c) 2 + I.root (2 * c * I.root (a * c) 2) 2 * x ^ k1 + c
      * (x ^ k1) ^ 2 ≠ 0 := fun h => hn5 (by linear_combination h)
  have hn7 : -(a * c) ≠ 0 := by
    rw [show -(a * c) = (-1) * a * c by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (H7)) (H8)
  have hn8 : I.root (a * c) 2 ≠ 0 := fun h => hn7 (by
    linear_combination -I.root (a * c) 2 * h + 1 * L.root_sq _ ((L.root_of_pos _ Hg1).1))
  have hn9 : 2 * c * I.root (a * c) 2 ≠ 0 := by
    rw [show 2 * c * I.root (a * c) 2 = 2 * c * I.root (a * c) 2 by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (H8)) (hn8)
  have hn10 : 2 * I.root (a * c) 2 * I.root (2 * c * I.root (a * c) 2) 2 ≠ 0 := by
    rw [show 2 * I.root (a * c) 2 * I.root (2 * c * I.root (a * c) 2) 2 = 2 * I.root (2 * c
        * I.root (a * c) 2) 2 * I.root (a * c) 2 by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) ((L.root_ne (L.root_of_nonneg _ Hg2) hn9))) (hn8)
  refine ⟨⟨⟨⟨H9, ⟨(L.root_of_pos _ Hg1).1, (L.root_of_nonneg _ Hg2)⟩, (L.root_of_pos _ Hg1).1,
      hp3.1⟩, ⟨⟨(L.root_of_pos _ Hg1).1, ⟨(L.root_of_pos _ Hg1).1, (L.root_of_nonneg _ Hg2)⟩,
      hp3.1⟩, hp1.1⟩, hn4⟩, ⟨H9, ⟨(L.root_of_pos _ Hg1).1, (L.root_of_nonneg _ Hg2)⟩,
      (L.root_of_pos _ Hg1).1, hp3.1⟩, ⟨⟨(L.root_of_pos _ Hg1).1, ⟨(L.root_of_pos _ Hg1).1,
      (L.root_of_nonneg _ Hg2)⟩, hp3.1⟩, hp1.1⟩, hn6⟩, ⟨⟨⟨(L.root_of_pos _ Hg1).1,
      (L.root_of_pos _ Hg1).1, (L.root_of_nonneg _ Hg2)⟩, hn10⟩, ⟨(L.root_of_pos _ Hg1).1,
      (L.root_of_pos _ Hg1).1, (L.root_of_nonneg _ Hg2)⟩, hn10⟩, ?_⟩
  have hx1 : P.pow (f * x) m ≠ 0 := (L.pow_ne H9)
  have hx2 : x ^ k1 ≠ 0 := (zpow_ne_zero k1 (L.pow.ne_zero _ _ H10))
  have hx3 : I.root (2 * c * I.root (a * c) 2) 2 ≠ 0 := (L.root_ne (L.root_of_nonneg _ Hg2) hn9)
  have hs1 := L.root_sq _ ((L.root_of_pos _ Hg1).1)
  have hd1 : c ≠ 0 := H8
  have hs2 := L.root_sq _ (L.root_of_nonneg _ Hg2)
  have hn11 : (2 * I.root (a * c) 2) ≠ 0 := by
    rw [show (2 * I.root (a * c) 2) = 2 * I.root (a * c) 2 by ring]
    exact mul_ne_zero (by norm_num) (hn8)
  have hd2 : (2 * I.root (a * c) 2) ≠ 0 := hn11
  generalize P.pow (f * x) m = X1 at *
  generalize x ^ k1 = X2 at *
  generalize I.root (a * c) 2 = X3 at *
  generalize I.root (2 * c * X3) 2 = X4 at *
  obtain rfl : a = X3 ^ 2 / c := (eq_div_iff hd1).2 (by linear_combination -hs1)
  have hv_hs1 := (div_ne_zero_iff.1 H7).1
  obtain rfl : c = X4 ^ 2 / (2 * X3) := (eq_div_iff hd2).2 (by linear_combination -hs2)
  have hv_hs2 := (div_ne_zero_iff.1 H8).1
  generalize eD1 : X3 + -1 * X4 * X2 + X4 ^ 2 / (2 * X3) * X2 ^ 2 = D1 at *
  generalize eD2 : X3 + X4 * X2 + X4 ^ 2 / (2 * X3) * X2 ^ 2 = D2 at *
  generalize eD3 : X3 ^ 2 / (X4 ^ 2 / (2 * X3)) + X4 ^ 2 / (2 * X3) * X2 ^ 4 = D3 at *
  field_simp
  subst eD1 eD2 eD3
  field_simp
  ring

theorem rule42_fractional_real : rule42.HoldsF .real := rule42_linear Laws.real

theorem rule42_fractional_complex : rule42.HoldsF .complex := rule42_linear Laws.complex

/-- RUBI 1.2.3.4 #113, with b^2 - 4 a c ≥ 0. -/
def rule43_nondegenerate : CRule where
  id := "integration.rubi_1_2_3_4_r113_nondegenerate"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.4 (f x)^m (d+e x^n)^q (a+b x^n+c x^(2 n))^p:113"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m")) (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.var "n"))))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .mul (.var "c") (.pow (.var "x") (.var "n2")))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .add (.app2 .mul (.var "e") (.pow (.int 2) (.int (-1)))) (.app2 .mul (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "e"))) (.pow (.app2 .mul (.int 2) (.app2 .root (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 2))) (.int (-1))))) (.var "I1")) (.app2 .mul (.app2 .add (.app2 .mul (.var "e") (.pow (.int 2) (.int (-1)))) (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "e")))) (.pow (.app2 .mul (.int 2) (.app2 .root (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 2))) (.int (-1))))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m")) (.pow (.app2 .add (.app2 .add (.app2 .mul (.var "b") (.pow (.int 2) (.int (-1)))) (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .root (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 2))) (.pow (.int 2) (.int (-1))))) (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))) (.int (-1))))),
    ("I2", (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m")) (.pow (.app2 .add (.app2 .add (.app2 .mul (.var "b") (.pow (.int 2) (.int (-1)))) (.app2 .mul (.app2 .root (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 2)) (.pow (.int 2) (.int (-1))))) (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))) (.int (-1)))))]
  independent := ["f", "m", "d", "e", "n", "a", "b", "c", "n2"]
  conditions := [.eq (.var "n2") (.app2 .mul (.int 2) (.var "n")),
    .ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0),
    .int (.var "n"),
    .gt (.var "n") (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ge (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0)]
  priority := 202852
  description := "RUBI 1.2.3.4 #113"
  provenance := migratedList "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.4 (f x)^m (d+e x^n)^q (a+b x^n+c x^(2 n))^p:113" "1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.4 (f x)^m (d+e x^n)^q (a+b x^n+c x^(2 n))^p.m#113"

theorem rule43_nondegenerate_linear [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule43_nondegenerate.conditions rule43_nondegenerate.body rule43_nondegenerate.result rule43_nondegenerate.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule43_nondegenerate, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed,
    String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self,
    ite_true, ite_false, true_and, and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero] at hc hF ⊢
  generalize env "f" = f, env "m" = m, env "d" = d, env "e" = e, env "n" = n, env "a" = a,
      env "b" = b, env "c" = c, env "n2" = n2 at *
  obtain ⟨rfl, H1, ⟨k1, rfl⟩, Hg1, H2, H3, H4, H5, H6, H7, H8, Hg2⟩ := hc
  obtain ⟨⟨H9, H10⟩, ⟨H11, H12⟩, H13⟩ := hF
  have hp1 := L.int_pow (v := x) (e := (k1 : 𝕜)) (r := x ^ k1) k1 (L.pow.ne_zero _ _ H11)
      (by ring) (rfl)
  have hz1 : x ^ (2 * k1) = (x ^ k1) ^ 2 := zpow_shift (n := k1) (L.pow.ne_zero _ _ H10) 2 0 (by ring) (by simp only [zpow_ofNat, pow_zero, mul_one])
  have hp2 := L.int_pow (v := x) (e := 2 * (k1 : 𝕜)) (r := (x ^ k1) ^ 2) (2
      * k1) (L.pow.ne_zero _ _ H12)
      (by push_cast; ring) (hz1)
  simp only [hp1.2, hp2.2] at H13 ⊢
  have hn1 : (x ^ k1) ^ 2 * c + x ^ k1 * b + a ≠ 0 := fun h => H13 (by linear_combination h)
  have hn2 : 4 * c * ((x ^ k1) ^ 2 * c + x ^ k1 * b + a) ≠ 0 := by
    rw [show 4 * c * ((x ^ k1) ^ 2 * c + x ^ k1 * b + a) = 4 * c * ((x ^ k1) ^ 2 * c + x ^ k1
        * b + a) by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (H8)) (hn1)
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
  have hn7 : 2 * I.root (b ^ 2 + -1 * 4 * a * c) 2 ≠ 0 := by
    rw [show 2 * I.root (b ^ 2 + -1 * 4 * a * c) 2 = 2 * I.root (b ^ 2 + -1 * 4 * a * c) 2 by ring]
    exact mul_ne_zero (by norm_num) ((L.root_ne (L.root_of_nonneg _ Hg2) H1))
  refine ⟨⟨⟨H9, ⟨(L.root_of_nonneg _ Hg2), hp1.1⟩, hn4⟩, H9, ⟨(L.root_of_nonneg _ Hg2), hp1.1⟩,
      hn6⟩, ⟨⟨(L.root_of_nonneg _ Hg2), hn7⟩, (L.root_of_nonneg _ Hg2), hn7⟩, ?_⟩
  have hx1 : I.root (b ^ 2 + -1 * 4 * a * c) 2 ≠ 0 := (L.root_ne (L.root_of_nonneg _ Hg2) H1)
  have hs1 := L.root_sq _ (L.root_of_nonneg _ Hg2)
  generalize P.pow (f * x) m = X1 at *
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

theorem rule43_nondegenerate_fractional_real : rule43_nondegenerate.HoldsF .real := rule43_nondegenerate_linear Laws.real

theorem rule43_nondegenerate_fractional_complex : rule43_nondegenerate.HoldsF .complex := rule43_nondegenerate_linear Laws.complex

/-- RUBI 1.2.3.4 #114, with -a c ≥ 0. -/
def rule44_nondegenerate : CRule where
  id := "integration.rubi_1_2_3_4_r114_nondegenerate"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.4 (f x)^m (d+e x^n)^q (a+b x^n+c x^(2 n))^p:114"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m")) (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.var "n"))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.var "n2")))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .mul (.var "e") (.pow (.int 2) (.int (-1)))) (.app2 .mul (.app2 .mul (.var "c") (.var "d")) (.pow (.app2 .mul (.int 2) (.app2 .root (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "c")) (.int 2))) (.int (-1)))))) (.var "I1")) (.app2 .mul (.app2 .add (.app2 .mul (.var "e") (.pow (.int 2) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "d")) (.pow (.app2 .mul (.int 2) (.app2 .root (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "c")) (.int 2))) (.int (-1))))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m")) (.pow (.app2 .add (.app2 .root (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "c")) (.int 2)) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.pow (.var "x") (.var "n")))) (.int (-1))))),
    ("I2", (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m")) (.pow (.app2 .add (.app2 .root (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "c")) (.int 2)) (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))) (.int (-1)))))]
  independent := ["f", "m", "d", "e", "n", "a", "c", "n2"]
  conditions := [.eq (.var "n2") (.app2 .mul (.int 2) (.var "n")),
    .int (.var "n"),
    .gt (.var "n") (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "c") (.int 0),
    .ge (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "c")) (.int 0)]
  priority := 202853
  description := "RUBI 1.2.3.4 #114"
  provenance := migratedList "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.4 (f x)^m (d+e x^n)^q (a+b x^n+c x^(2 n))^p:114" "1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.4 (f x)^m (d+e x^n)^q (a+b x^n+c x^(2 n))^p.m#114"

theorem rule44_nondegenerate_linear [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule44_nondegenerate.conditions rule44_nondegenerate.body rule44_nondegenerate.result rule44_nondegenerate.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule44_nondegenerate, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed,
    String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self,
    ite_true, ite_false, true_and, and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, OfNat.ofNat_ne_zero] at hc hF ⊢
  generalize env "f" = f, env "m" = m, env "d" = d, env "e" = e, env "n" = n, env "a" = a,
      env "c" = c, env "n2" = n2 at *
  obtain ⟨rfl, ⟨k1, rfl⟩, Hg1, H1, H2, H3, H4, H5, H6, Hg2⟩ := hc
  obtain ⟨⟨H7, H8⟩, H9, H10⟩ := hF
  have hp1 := L.int_pow (v := x) (e := (k1 : 𝕜)) (r := x ^ k1) k1 (L.pow.ne_zero _ _ H8)
      (by ring) (rfl)
  have hz1 : x ^ (2 * k1) = (x ^ k1) ^ 2 := zpow_shift (n := k1) (L.pow.ne_zero _ _ H8) 2 0 (by ring) (by simp only [zpow_ofNat, pow_zero, mul_one])
  have hp2 := L.int_pow (v := x) (e := 2 * (k1 : 𝕜)) (r := (x ^ k1) ^ 2) (2
      * k1) (L.pow.ne_zero _ _ H9)
      (by push_cast; ring) (hz1)
  simp only [hp1.2, hp2.2] at H10 ⊢
  have hn1 : (x ^ k1) ^ 2 * c + a ≠ 0 := fun h => H10 (by linear_combination h)
  have hn2 : c * ((x ^ k1) ^ 2 * c + a) ≠ 0 := by
    rw [show c * ((x ^ k1) ^ 2 * c + a) = c * ((x ^ k1) ^ 2 * c + a) by ring]
    exact mul_ne_zero (H6) (hn1)
  have hn3 : x ^ k1 * c - I.root (-1 * a * c) 2 ≠ 0 := fun h => hn2 (by
    linear_combination (x ^ k1 * c + I.root (-1 * a * c) 2) * h + 1
        * L.root_sq _ (L.root_of_nonneg _ Hg2))
  have hn4 : I.root (-1 * a * c) 2 + -1 * c * x ^ k1 ≠ 0 := fun h => hn3 (by linear_combination -h)
  have hn5 : x ^ k1 * c + I.root (-1 * a * c) 2 ≠ 0 := fun h => hn2 (by
    linear_combination (x ^ k1 * c - I.root (-1 * a * c) 2) * h + 1
        * L.root_sq _ (L.root_of_nonneg _ Hg2))
  have hn6 : I.root (-1 * a * c) 2 + c * x ^ k1 ≠ 0 := fun h => hn5 (by linear_combination h)
  have hn7 : 2 * I.root (-1 * a * c) 2 ≠ 0 := by
    rw [show 2 * I.root (-1 * a * c) 2 = 2 * I.root (-1 * a * c) 2 by ring]
    exact mul_ne_zero (by norm_num) ((L.root_ne (L.root_of_nonneg _ Hg2) (mul_ne_zero (mul_ne_zero (by norm_num) (H5)) (H6))))
  refine ⟨⟨⟨H7, ⟨(L.root_of_nonneg _ Hg2), hp1.1⟩, hn4⟩, H7, ⟨(L.root_of_nonneg _ Hg2), hp1.1⟩,
      hn6⟩, ⟨⟨(L.root_of_nonneg _ Hg2), hn7⟩, (L.root_of_nonneg _ Hg2), hn7⟩, ?_⟩
  have hx1 : I.root (-1 * a
      * c) 2 ≠ 0 := (L.root_ne (L.root_of_nonneg _ Hg2) (mul_ne_zero (mul_ne_zero (by norm_num) (H5)) (H6)))
  have hs1 := L.root_sq _ (L.root_of_nonneg _ Hg2)
  generalize P.pow (f * x) m = X1 at *
  generalize x ^ k1 = X2 at *
  generalize I.root (-1 * a * c) 2 = X3 at *
  have hd_hs1 : -c ≠ 0 := by simp only [ne_eq, neg_eq_zero, not_false_eq_true, *]
  obtain rfl : a = X3 ^ 2 / -c := (eq_div_iff hd_hs1).2 (by linear_combination -hs1)
  generalize eD1 : X3 + -1 * c * X2 = D1 at *
  generalize eD2 : X3 + c * X2 = D2 at *
  generalize eD3 : X3 ^ 2 / -c + c * X2 ^ 2 = D3 at *
  field_simp
  subst eD1 eD2 eD3
  field_simp
  ring

theorem rule44_nondegenerate_fractional_real : rule44_nondegenerate.HoldsF .real := rule44_nondegenerate_linear Laws.real

theorem rule44_nondegenerate_fractional_complex : rule44_nondegenerate.HoldsF .complex := rule44_nondegenerate_linear Laws.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule27_reduction [CharZero 𝕜] (L : Laws I P) (O : OrderLaws I) :
    AntiderivRecHoldsF I P "x" rule27.conditions rule27.body rule27.result rule27.integrals := by
  refine L.reduction (derivative% rule27) rfl (by decide) fun env hc x hF => ?_
  simp only [rule27, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, Smooth] at hc hF ⊢
  generalize env "f" = f, env "m" = m, env "d" = d, env "e" = e, env "n" = n, env "a" = a,
      env "b" = b, env "c" = c, env "n2" = n2, env "p" = p at *
  obtain ⟨rfl, H1, ⟨k1, rfl⟩, Hg1, Hg2, Ho1, H2, ⟨k2, rfl⟩, H3, H4, H5, H6, H7, H8⟩ := hc
  obtain ⟨⟨H9, H10⟩, ⟨H11, H12⟩, H13⟩ := hF
  have hp1 := L.int_pow (v := x) (e := (k1 : 𝕜)) (r := x ^ k1) k1 (L.pow.ne_zero _ _ H11)
      (by ring) (rfl)
  have hz1 : x ^ (2 * k1) = (x ^ k1) ^ 2 := zpow_shift (n := k1) (L.pow.ne_zero _ _ H10) 2 0
      (by ring) (by simp only [zpow_ofNat, pow_zero, mul_one])
  have hp2 := L.int_pow (v := x) (e := 2 * (k1 : 𝕜)) (r := (x ^ k1) ^ 2) (2
      * k1) (L.pow.ne_zero _ _ H12)
      (by push_cast; ring) (hz1)
  have hp3 := L.shift (v := f * x) (e := m + 1) (r := P.pow (f * x) m * (f * x)) 1 1 H9 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp4 := L.int_pow (v := f) (e := (k1 : 𝕜)) (r := f ^ k1) k1 (H3)
      (by ring) (rfl)
  have hp5 := L.shift (v := f * x) (e := m + 1 + -1) (r := P.pow (f * x) m) 1 0 H9 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hz2 : x ^ (k1 - 1) = x ^ k1
      * x⁻¹ := zpow_shift (n := k1) (L.pow.ne_zero _ _ H10) 1 (-1) (by ring)
          (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp6 := L.int_pow (v := x) (e := (k1 : 𝕜) + -1) (r := x ^ k1
      * x⁻¹) (k1 - 1) ((L.pow.ne_zero _ _ H10))
      (by push_cast; ring) (hz2)
  have hz3 : x ^ (2 * k1 - 1) = (x ^ k1) ^ 2
      * x⁻¹ := zpow_shift (n := k1) (L.pow.ne_zero _ _ H10) 2 (-1) (by ring)
          (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp7 := L.int_pow (v := x) (e := 2 * (k1 : 𝕜) + -1) (r := (x ^ k1) ^ 2 * x⁻¹) (2
      * k1 - 1) ((L.pow.ne_zero _ _ H10))
      (by push_cast; ring) (hz3)
  have hb1 : (f * x) ^ k1 = f ^ k1 * x ^ k1 := by
    rw [show f * x = f * x by ring, mul_zpow]
  have hp8 := L.shift (v := f * x) (e := m + (k1 : 𝕜)) (r := P.pow (f * x) m * (f ^ k1
      * x ^ k1)) 1 k1 H9 rfl
      (by push_cast; ring) (by rw [hb1]; simp only [zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, hp6.2, hp7.2, hp8.2] at H13 ⊢
  have hn1 : (x ^ k1) ^ 2 * c + x ^ k1
      * b + a ≠ 0 := fun h => (L.pow.ne_zero _ _ H13) (by linear_combination h)
  have hp9 := L.int_pow (v := a + b * x ^ k1 + c
      * (x ^ k1) ^ 2) (e := (k2 : 𝕜)) (r := ((x ^ k1) ^ 2 * c + x ^ k1
      * b + a) ^ k2) k2 (L.pow.ne_zero _ _ H13)
      (by ring) (by
      rw [show a + b * x ^ k1 + c * (x ^ k1) ^ 2 = ((x ^ k1) ^ 2 * c + x ^ k1 * b + a) by ring, ])
  have hz4 : ((x ^ k1) ^ 2 * c + x ^ k1 * b + a) ^ (k2 - 1) = ((x ^ k1) ^ 2 * c + x ^ k1
      * b + a) ^ k2 * ((x ^ k1) ^ 2 * c + x ^ k1
      * b + a)⁻¹ := zpow_shift (n := k2) hn1 1 (-1) (by ring) (by simp only [zpow_neg, zpow_ofNat,
      pow_one])
  have hp10 := L.int_pow (v := a + b * x ^ k1 + c
      * (x ^ k1) ^ 2) (e := (k2 : 𝕜) + -1) (r := ((x ^ k1) ^ 2 * c + x ^ k1 * b + a) ^ k2
      * ((x ^ k1) ^ 2 * c + x ^ k1 * b + a)⁻¹) (k2 - 1) ((L.pow.ne_zero _ _ H13))
      (by push_cast; ring) (by
      rw [show a + b * x ^ k1 + c * (x ^ k1) ^ 2 = ((x ^ k1) ^ 2 * c + x ^ k1 * b + a) by ring,
          hz4])
  have hp11 := L.int_pow (v := a + b * x ^ k1 + c * (x ^ k1) ^ 2) (e := (k2 : 𝕜) + -1
      * 1) (r := ((x ^ k1) ^ 2 * c + x ^ k1 * b + a) ^ k2 * ((x ^ k1) ^ 2 * c + x ^ k1
      * b + a)⁻¹) (k2 - 1) ((L.pow.ne_zero _ _ H13))
      (by push_cast; ring) (by
      rw [show a + b * x ^ k1 + c * (x ^ k1) ^ 2 = ((x ^ k1) ^ 2 * c + x ^ k1 * b + a) by ring,
          hz4])
  simp only [hp9.2, hp10.2, hp11.2]
  have hn2 : m + 1 ≠ 0 := fun h => O.combination _ _ _ _ 1 0 0 (by decide) Ho1 Ho1
      (by push_cast; linear_combination -h)
  have hn3 : m + 2 * (k1 : 𝕜) * (k2 : 𝕜) + (k1 : 𝕜) + 1 ≠ 0 := fun h => H2 (by linear_combination h)
  have hn4 : f * (m + 1) * (m + (k1 : 𝕜) * (2 * (k2 : 𝕜) + 1) + 1) ≠ 0 := by
    rw [show f * (m + 1) * (m + (k1 : 𝕜) * (2 * (k2 : 𝕜) + 1) + 1) = f * (m + 1) * (m + 2
        * (k1 : 𝕜) * (k2 : 𝕜) + (k1 : 𝕜) + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (H3) (hn2)) (hn3)
  have hn5 : f ^ k1 * (m + 1) * (m + (k1 : 𝕜) * (2 * (k2 : 𝕜) + 1) + 1) ≠ 0 := by
    rw [show f ^ k1 * (m + 1) * (m + (k1 : 𝕜) * (2 * (k2 : 𝕜) + 1) + 1) = f ^ k1 * (m + 1)
        * (m + 2 * (k1 : 𝕜) * (k2 : 𝕜) + (k1 : 𝕜) + 1) by ring]
    exact mul_ne_zero (mul_ne_zero ((zpow_ne_zero k1 H3)) (hn2)) (hn3)
  refine ⟨⟨⟨hp8.1, ⟨hp1.1, hp2.1⟩, hp11.1⟩, hp1.1⟩, ⟨⟨⟨⟨hp3.1, ⟨hp1.1, hp2.1⟩, hp9.1⟩, hp1.1⟩,
      hn4⟩, hp4.1, hn5⟩, ?_⟩
  have hx1 : f ^ k1 ≠ 0 := (zpow_ne_zero k1 H3)
  have hx2 : x ≠ 0 := (L.pow.ne_zero _ _ H10)
  have hn6 : (x ^ k1) ^ 2 * c + x ^ k1 * b + a ≠ 0 := fun h => hn1 (by linear_combination h)
  have hn7 : m + 1 ≠ 0 := fun h => hn2 (by linear_combination h)
  generalize P.pow (f * x) m = X1 at *
  generalize x ^ k1 = X2 at *
  generalize f ^ k1 = X3 at *
  generalize (X2 ^ 2 * c + X2 * b + a) ^ k2 = X4 at *
  generalize eD1 : X2 ^ 2 * c + X2 * b + a = D1 at *
  generalize eD2 : m + 1 = D2 at *
  generalize eD3 : m + (k1 : 𝕜) * (2 * (k2 : 𝕜) + 1) + 1 = D3 at *
  field_simp
  subst eD1 eD2 eD3
  ring

theorem rule27_fractional_real : rule27.HoldsF .real := rule27_reduction Laws.real .real

theorem rule27_fractional_complex : rule27.HoldsF .complex := rule27_reduction Laws.complex .complex

theorem rule28_reduction [CharZero 𝕜] (L : Laws I P) (O : OrderLaws I) :
    AntiderivRecHoldsF I P "x" rule28.conditions rule28.body rule28.result rule28.integrals := by
  refine L.reduction (derivative% rule28) rfl (by decide) fun env hc x hF => ?_
  simp only [rule28, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, Smooth] at hc hF ⊢
  generalize env "f" = f, env "m" = m, env "d" = d, env "e" = e, env "n" = n, env "a" = a,
      env "c" = c, env "n2" = n2, env "p" = p at *
  obtain ⟨rfl, ⟨k1, rfl⟩, Hg1, Hg2, Ho1, H1, ⟨k2, rfl⟩, H2, H3, H4, H5, H6⟩ := hc
  obtain ⟨⟨H7, H8⟩, H9, H10⟩ := hF
  have hp1 := L.int_pow (v := x) (e := (k1 : 𝕜)) (r := x ^ k1) k1 (L.pow.ne_zero _ _ H8)
      (by ring) (rfl)
  have hz1 : x ^ (2 * k1) = (x ^ k1) ^ 2 := zpow_shift (n := k1) (L.pow.ne_zero _ _ H8) 2 0
      (by ring) (by simp only [zpow_ofNat, pow_zero, mul_one])
  have hp2 := L.int_pow (v := x) (e := 2 * (k1 : 𝕜)) (r := (x ^ k1) ^ 2) (2
      * k1) (L.pow.ne_zero _ _ H9)
      (by push_cast; ring) (hz1)
  have hp3 := L.shift (v := f * x) (e := m + 1) (r := P.pow (f * x) m * (f * x)) 1 1 H7 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp4 := L.int_pow (v := f) (e := (k1 : 𝕜)) (r := f ^ k1) k1 (H2)
      (by ring) (rfl)
  have hp5 := L.shift (v := f * x) (e := m + 1 + -1) (r := P.pow (f * x) m) 1 0 H7 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hz2 : x ^ (2 * k1 - 1) = (x ^ k1) ^ 2
      * x⁻¹ := zpow_shift (n := k1) (L.pow.ne_zero _ _ H8) 2 (-1) (by ring)
          (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp6 := L.int_pow (v := x) (e := 2 * (k1 : 𝕜) + -1) (r := (x ^ k1) ^ 2 * x⁻¹) (2
      * k1 - 1) ((L.pow.ne_zero _ _ H8))
      (by push_cast; ring) (hz2)
  have hz3 : x ^ (k1 - 1) = x ^ k1
      * x⁻¹ := zpow_shift (n := k1) (L.pow.ne_zero _ _ H8) 1 (-1) (by ring)
          (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp7 := L.int_pow (v := x) (e := (k1 : 𝕜) + -1) (r := x ^ k1
      * x⁻¹) (k1 - 1) ((L.pow.ne_zero _ _ H8))
      (by push_cast; ring) (hz3)
  have hb1 : (f * x) ^ k1 = f ^ k1 * x ^ k1 := by
    rw [show f * x = f * x by ring, mul_zpow]
  have hp8 := L.shift (v := f * x) (e := m + (k1 : 𝕜)) (r := P.pow (f * x) m * (f ^ k1
      * x ^ k1)) 1 k1 H7 rfl
      (by push_cast; ring) (by rw [hb1]; simp only [zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, hp6.2, hp7.2, hp8.2] at H10 ⊢
  have hn1 : (x ^ k1) ^ 2 * c + a ≠ 0 := fun h => (L.pow.ne_zero _ _ H10) (by linear_combination h)
  have hp9 := L.int_pow (v := a + c * (x ^ k1) ^ 2) (e := (k2 : 𝕜)) (r := ((x ^ k1) ^ 2
      * c + a) ^ k2) k2 (L.pow.ne_zero _ _ H10)
      (by ring) (by
      rw [show a + c * (x ^ k1) ^ 2 = ((x ^ k1) ^ 2 * c + a) by ring, ])
  have hz4 : ((x ^ k1) ^ 2 * c + a) ^ (k2 - 1) = ((x ^ k1) ^ 2 * c + a) ^ k2 * ((x ^ k1) ^ 2
      * c + a)⁻¹ := zpow_shift (n := k2) hn1 1 (-1) (by ring) (by simp only [zpow_neg, zpow_ofNat,
      pow_one])
  have hp10 := L.int_pow (v := a + c * (x ^ k1) ^ 2) (e := (k2 : 𝕜) + -1) (r := ((x ^ k1) ^ 2
      * c + a) ^ k2 * ((x ^ k1) ^ 2 * c + a)⁻¹) (k2 - 1) ((L.pow.ne_zero _ _ H10))
      (by push_cast; ring) (by
      rw [show a + c * (x ^ k1) ^ 2 = ((x ^ k1) ^ 2 * c + a) by ring, hz4])
  have hp11 := L.int_pow (v := a + c * (x ^ k1) ^ 2) (e := (k2 : 𝕜) + -1 * 1) (r := ((x ^ k1) ^ 2
      * c + a) ^ k2 * ((x ^ k1) ^ 2 * c + a)⁻¹) (k2 - 1) ((L.pow.ne_zero _ _ H10))
      (by push_cast; ring) (by
      rw [show a + c * (x ^ k1) ^ 2 = ((x ^ k1) ^ 2 * c + a) by ring, hz4])
  simp only [hp9.2, hp10.2, hp11.2]
  have hn2 : m + 1 ≠ 0 := fun h => O.combination _ _ _ _ 1 0 0 (by decide) Ho1 Ho1
      (by push_cast; linear_combination -h)
  have hn3 : m + 2 * (k1 : 𝕜) * (k2 : 𝕜) + (k1 : 𝕜) + 1 ≠ 0 := fun h => H1 (by linear_combination h)
  have hn4 : f * (m + 1) * (m + (k1 : 𝕜) * (2 * (k2 : 𝕜) + 1) + 1) ≠ 0 := by
    rw [show f * (m + 1) * (m + (k1 : 𝕜) * (2 * (k2 : 𝕜) + 1) + 1) = f * (m + 1) * (m + 2
        * (k1 : 𝕜) * (k2 : 𝕜) + (k1 : 𝕜) + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (H2) (hn2)) (hn3)
  have hn5 : f ^ k1 * (m + 1) * (m + (k1 : 𝕜) * (2 * (k2 : 𝕜) + 1) + 1) ≠ 0 := by
    rw [show f ^ k1 * (m + 1) * (m + (k1 : 𝕜) * (2 * (k2 : 𝕜) + 1) + 1) = f ^ k1 * (m + 1)
        * (m + 2 * (k1 : 𝕜) * (k2 : 𝕜) + (k1 : 𝕜) + 1) by ring]
    exact mul_ne_zero (mul_ne_zero ((zpow_ne_zero k1 H2)) (hn2)) (hn3)
  refine ⟨⟨⟨hp8.1, hp2.1, hp11.1⟩, hp1.1⟩, ⟨⟨⟨⟨hp3.1, hp2.1, hp9.1⟩, hp1.1⟩, hn4⟩, hp4.1, hn5⟩, ?_⟩
  have hx1 : f ^ k1 ≠ 0 := (zpow_ne_zero k1 H2)
  have hx2 : x ≠ 0 := (L.pow.ne_zero _ _ H8)
  have hn6 : (x ^ k1) ^ 2 * c + a ≠ 0 := fun h => hn1 (by linear_combination h)
  have hn7 : m + 1 ≠ 0 := fun h => hn2 (by linear_combination h)
  generalize P.pow (f * x) m = X1 at *
  generalize x ^ k1 = X2 at *
  generalize f ^ k1 = X3 at *
  generalize (X2 ^ 2 * c + a) ^ k2 = X4 at *
  generalize eD1 : X2 ^ 2 * c + a = D1 at *
  generalize eD2 : m + 1 = D2 at *
  generalize eD3 : m + (k1 : 𝕜) * (2 * (k2 : 𝕜) + 1) + 1 = D3 at *
  field_simp
  subst eD1 eD2 eD3
  ring

theorem rule28_fractional_real : rule28.HoldsF .real := rule28_reduction Laws.real .real

theorem rule28_fractional_complex : rule28.HoldsF .complex := rule28_reduction Laws.complex .complex

theorem rule31_reduction [CharZero 𝕜] (L : Laws I P) (O : OrderLaws I) :
    AntiderivRecHoldsF I P "x" rule31.conditions rule31.body rule31.result rule31.integrals := by
  refine L.reduction (derivative% rule31) rfl (by decide) fun env hc x hF => ?_
  simp only [rule31, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, Smooth] at hc hF ⊢
  generalize env "f" = f, env "m" = m, env "d" = d, env "e" = e, env "n" = n, env "a" = a,
      env "b" = b, env "c" = c, env "n2" = n2, env "p" = p at *
  obtain ⟨rfl, H1, ⟨k1, rfl⟩, Hg1, Ho1, Ho2, ⟨k2, rfl⟩, H2, H3, H4, H5, H6, H7, H8⟩ := hc
  obtain ⟨⟨H9, H10⟩, ⟨H11, H12⟩, H13⟩ := hF
  have hp1 := L.int_pow (v := x) (e := (k1 : 𝕜)) (r := x ^ k1) k1 (L.pow.ne_zero _ _ H11)
      (by ring) (rfl)
  have hz1 : x ^ (2 * k1) = (x ^ k1) ^ 2 := zpow_shift (n := k1) (L.pow.ne_zero _ _ H10) 2 0
      (by ring) (by simp only [zpow_ofNat, pow_zero, mul_one])
  have hp2 := L.int_pow (v := x) (e := 2 * (k1 : 𝕜)) (r := (x ^ k1) ^ 2) (2
      * k1) (L.pow.ne_zero _ _ H12)
      (by push_cast; ring) (hz1)
  have hz2 : f ^ (k1 - 1) = f ^ k1
      * f⁻¹ := zpow_shift (n := k1) H2 1 (-1) (by ring) (by simp only [zpow_neg, zpow_ofNat,
      pow_one])
  have hp3 := L.int_pow (v := f) (e := (k1 : 𝕜) + -1 * 1) (r := f ^ k1 * f⁻¹) (k1 - 1) (H2)
      (by push_cast; ring) (hz2)
  have hz3 : f ^ (1 - k1) = (f ^ k1)⁻¹
      * f := zpow_shift (n := k1) H2 (-1) 1 (by ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hz4 : x ^ (1 - k1) = (x ^ k1)⁻¹
      * x := zpow_shift (n := k1) (L.pow.ne_zero _ _ H10) (-1) 1 (by ring) (by simp only [zpow_neg,
      zpow_ofNat, pow_one])
  have hb1 : (f * x) ^ (1 - k1) = (f ^ k1)⁻¹ * f * ((x ^ k1)⁻¹ * x) := by
    rw [show f * x = f * x by ring, mul_zpow, hz3, hz4]
  have hp4 := L.shift (v := f * x) (e := m + -1 * (k1 : 𝕜) + 1) (r := P.pow (f * x) m
      * ((f ^ k1)⁻¹ * f * ((x ^ k1)⁻¹ * x))) 1 (1 - k1) H9 rfl
      (by push_cast; ring) (by rw [hb1]; simp only [zpow_ofNat, pow_one])
  have hp5 := L.int_pow (v := f) (e := (k1 : 𝕜)) (r := f ^ k1) k1 (H2)
      (by ring) (rfl)
  have hz5 : f ^ (-k1) = (f ^ k1)⁻¹ := zpow_shift (n := k1) H2 (-1) 0 (by ring)
      (by simp only [zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hz6 : x ^ (-k1) = (x ^ k1)⁻¹ := zpow_shift (n := k1) (L.pow.ne_zero _ _ H10) (-1) 0
      (by ring) (by simp only [zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hb2 : (f * x) ^ (-k1) = (f ^ k1)⁻¹ * (x ^ k1)⁻¹ := by
    rw [show f * x = f * x by ring, mul_zpow, hz5, hz6]
  have hp6 := L.shift (v := f * x) (e := m + -1 * (k1 : 𝕜) + 1 + -1) (r := P.pow (f * x) m
      * ((f ^ k1)⁻¹ * (x ^ k1)⁻¹)) 1 (-k1) H9 rfl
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
  have hp9 := L.shift (v := f * x) (e := m + -1 * (k1 : 𝕜)) (r := P.pow (f * x) m * ((f ^ k1)⁻¹
      * (x ^ k1)⁻¹)) 1 (-k1) H9 rfl
      (by push_cast; ring) (by rw [hb2]; simp only [zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, hp6.2, hp7.2, hp8.2, hp9.2] at H13 ⊢
  have hn1 : (x ^ k1) ^ 2 * c + x ^ k1
      * b + a ≠ 0 := fun h => (L.pow.ne_zero _ _ H13) (by linear_combination h)
  have hp10 := L.int_pow (v := a + b * x ^ k1 + c
      * (x ^ k1) ^ 2) (e := (k2 : 𝕜)) (r := ((x ^ k1) ^ 2 * c + x ^ k1
      * b + a) ^ k2) k2 (L.pow.ne_zero _ _ H13)
      (by ring) (by
      rw [show a + b * x ^ k1 + c * (x ^ k1) ^ 2 = ((x ^ k1) ^ 2 * c + x ^ k1 * b + a) by ring, ])
  have hz9 : ((x ^ k1) ^ 2 * c + x ^ k1 * b + a) ^ (k2 + 1) = ((x ^ k1) ^ 2 * c + x ^ k1
      * b + a) ^ k2 * ((x ^ k1) ^ 2 * c + x ^ k1
      * b + a) := zpow_shift (n := k2) hn1 1 1 (by ring) (by simp only [zpow_ofNat, pow_one])
  have hp11 := L.int_pow (v := a + b * x ^ k1 + c
      * (x ^ k1) ^ 2) (e := (k2 : 𝕜) + 1) (r := ((x ^ k1) ^ 2 * c + x ^ k1 * b + a) ^ k2
      * ((x ^ k1) ^ 2 * c + x ^ k1 * b + a)) (k2 + 1) ((L.pow.ne_zero _ _ H13))
      (by push_cast; ring) (by
      rw [show a + b * x ^ k1 + c * (x ^ k1) ^ 2 = ((x ^ k1) ^ 2 * c + x ^ k1 * b + a) by ring,
          hz9])
  have hp12 := L.int_pow (v := a + b * x ^ k1 + c
      * (x ^ k1) ^ 2) (e := (k2 : 𝕜) + 1 + -1) (r := ((x ^ k1) ^ 2 * c + x ^ k1
      * b + a) ^ k2) k2 ((L.pow.ne_zero _ _ H13))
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
  refine ⟨⟨⟨hp9.1, ⟨hp1.1, hp2.1⟩, hp11.1⟩, hp1.1⟩, ⟨⟨⟨⟨⟨hp3.1, hp4.1⟩, ⟨hp1.1, hp2.1⟩, hp11.1⟩,
      hp1.1⟩, hn4⟩, hp5.1, hn4⟩, ?_⟩
  have hx1 : f ^ k1 ≠ 0 := (zpow_ne_zero k1 H2)
  have hx2 : x ^ k1 ≠ 0 := (zpow_ne_zero k1 (L.pow.ne_zero _ _ H10))
  have hx3 : x ≠ 0 := (L.pow.ne_zero _ _ H10)
  have hx4 : (k1 : 𝕜) ≠ 0 := (L.root_of_pos _ Hg1).2
  have hn5 : (k2 : 𝕜) + 1 ≠ 0 := fun h => hn2 (by linear_combination h)
  generalize P.pow (f * x) m = X1 at *
  generalize x ^ k1 = X2 at *
  generalize f ^ k1 = X3 at *
  generalize (X2 ^ 2 * c + X2 * b + a) ^ k2 = X4 at *
  generalize eD1 : (k2 : 𝕜) + 1 = D1 at *
  generalize eD2 : b ^ 2 + -1 * 4 * a * c = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rule31_fractional_real : rule31.HoldsF .real := rule31_reduction Laws.real .real

theorem rule31_fractional_complex : rule31.HoldsF .complex := rule31_reduction Laws.complex .complex

end

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule39_linear [CharZero 𝕜] (N : NearLaws I P)
    (H : ∀ u p, P.powDefined u p → (¬∃ k : ℤ, p = k) → I.rootDefined u 2) :
    AntiderivRecHoldsF I P "x" rule39.conditions rule39.body rule39.result rule39.integrals := by
  have L := N.toLaws
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule39, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero] at hc hF ⊢
  generalize env "f" = f, env "m" = m, env "d" = d, env "e" = e, env "n" = n, env "a" = a, env "b" = b, env "c" = c, env "n2" = n2 at *
  obtain ⟨rfl, hn1, hn2, ⟨h1, hq0⟩, ⟨-, h2⟩, hr0⟩ := hc
  have hx : P.powDefined x n := by tauto
  have hfx : P.powDefined (f * x) m := by tauto
  obtain ⟨hy, hY⟩ : P.powDefined x (n * 2⁻¹) ∧ P.pow x n = P.pow x (n * 2⁻¹) ^ 2 := by
    rcases hn2 with hn2 | hf0
    · exact L.half_exponent H hx hn2
    · exact L.half_exponent_of H hx (N.scale f x m (.inr hf0) hfx).2.1 hn1
  have hY2 := L.pow_two_mul hx
  simp only [hY2, hY] at hF ⊢
  have hF : a + b * P.pow x (n * 2⁻¹) ^ 2 + c * (P.pow x (n * 2⁻¹) ^ 2) ^ 2 ≠ 0 := by tauto
  have hYn := L.alg.ne_zero _ _ hx
  rw [hY] at hYn
  have hY0 : P.pow x (n * 2⁻¹) ≠ 0 := fun h => hYn (by rw [h]; ring)
  have hs1 := L.root_sq _ h1
  have hs2 := L.root_sq _ h2
  clear hY hY2 hYn
  generalize P.pow x (n * 2⁻¹) = X at *
  generalize hqv : I.root (a * c) 2 = q at *
  generalize hrv : I.root (2 * c * q + -1 * b * c) 2 = r at *
  have hc0 : c ≠ 0 := by
    rintro rfl
    exact pow_ne_zero 2 hq0 (by rw [hs1, mul_zero])
  have hf : a + b * X ^ 2 + c * (X ^ 2) ^ 2 =
      c⁻¹ * ((q + -1 * r * X + c * X ^ 2) * (q + r * X + c * X ^ 2)) := by
    rw [eq_inv_mul_iff_mul_eq₀ hc0]
    linear_combination -hs1 + X ^ 2 * hs2
  rw [hf] at hF ⊢
  obtain ⟨hf1, hf2⟩ := mul_ne_zero_iff.1 (right_ne_zero_of_mul hF)
  have hk : 2 * q * r ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero hq0) hr0
  refine ⟨by tauto, by tauto, ?_⟩
  clear hf hs1 hs2 hF hqv hrv h1 h2 hk
  generalize e1 : q + -1 * r * X + c * X ^ 2 = D1 at *
  generalize e2 : q + r * X + c * X ^ 2 = D2 at *
  field_simp
  subst e1 e2
  ring

theorem rule39_fractional_real : rule39.HoldsF .real := rule39_linear NearLaws.real
    root_of_not_int_real

theorem rule39_fractional_complex : rule39.HoldsF .complex := rule39_linear NearLaws.complex
    root_of_not_int_complex

end

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule41_linear [CharZero 𝕜] (N : NearLaws I P)
    (H : ∀ u p, P.powDefined u p → (¬∃ k : ℤ, p = k) → I.rootDefined u 2) :
    AntiderivRecHoldsF I P "x" rule41.conditions rule41.body rule41.result rule41.integrals := by
  have L := N.toLaws
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule41, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero] at hc hF ⊢
  generalize env "f" = f, env "m" = m, env "d" = d, env "e" = e, env "n" = n, env "a" = a, env "b" = b, env "c" = c, env "n2" = n2 at *
  obtain ⟨rfl, hn1, hn2, ⟨h1, hq0⟩, ⟨-, h2⟩, hr0⟩ := hc
  have hx : P.powDefined x n := by tauto
  have hfx : P.powDefined (f * x) m := by tauto
  obtain ⟨hy, hY⟩ : P.powDefined x (n * 2⁻¹) ∧ P.pow x n = P.pow x (n * 2⁻¹) ^ 2 := by
    rcases hn2 with hn2 | hf0
    · exact L.half_exponent H hx hn2
    · exact L.half_exponent_of H hx (N.scale f x m (.inr hf0) hfx).2.1 hn1
  have hY2 := L.pow_two_mul hx
  simp only [hY2, hY] at hF ⊢
  have hF : a + b * P.pow x (n * 2⁻¹) ^ 2 + c * (P.pow x (n * 2⁻¹) ^ 2) ^ 2 ≠ 0 := by tauto
  have hYn := L.alg.ne_zero _ _ hx
  rw [hY] at hYn
  have hY0 : P.pow x (n * 2⁻¹) ≠ 0 := fun h => hYn (by rw [h]; ring)
  have hs1 := L.root_sq _ h1
  have hs2 := L.root_sq _ h2
  clear hY hY2 hYn
  generalize P.pow x (n * 2⁻¹) = X at *
  generalize hqv : I.root (a * c) 2 = q at *
  generalize hrv : I.root (2 * c * q + -1 * b * c) 2 = r at *
  have hc0 : c ≠ 0 := by
    rintro rfl
    exact pow_ne_zero 2 hq0 (by rw [hs1, mul_zero])
  have hf : a + b * X ^ 2 + c * (X ^ 2) ^ 2 =
      c⁻¹ * ((q + -1 * r * X + c * X ^ 2) * (q + r * X + c * X ^ 2)) := by
    rw [eq_inv_mul_iff_mul_eq₀ hc0]
    linear_combination -hs1 + X ^ 2 * hs2
  rw [hf] at hF ⊢
  obtain ⟨hf1, hf2⟩ := mul_ne_zero_iff.1 (right_ne_zero_of_mul hF)
  have hk : 2 * q * r ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero hq0) hr0
  refine ⟨by tauto, by tauto, ?_⟩
  clear hf hs1 hs2 hF hqv hrv h1 h2 hk
  generalize e1 : q + -1 * r * X + c * X ^ 2 = D1 at *
  generalize e2 : q + r * X + c * X ^ 2 = D2 at *
  field_simp
  subst e1 e2
  ring

theorem rule41_fractional_real : rule41.HoldsF .real := rule41_linear NearLaws.real
    root_of_not_int_real

theorem rule41_fractional_complex : rule41.HoldsF .complex := rule41_linear NearLaws.complex
    root_of_not_int_complex

end

end OSR.Rubi.S1_2_3_4
