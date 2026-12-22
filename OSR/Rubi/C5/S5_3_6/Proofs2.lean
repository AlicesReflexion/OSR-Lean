module

public import OSR.Toolkit.LinearCombination
public import Mathlib.Analysis.Real.Pi.Bounds
public import OSR.Calculus
public import OSR.IntegrationFindings
public import OSR.Interp
public import OSR.Registry
public import OSR.Rewrite
public import OSR.Rubi.C5.S5_3.Lemmas
public import OSR.Rubi.C5.S5_3_6.Stated
public import OSR.Rule
public import OSR.SymDeriv
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.ComplexSquareRoots
public import OSR.Toolkit.General
public import OSR.Toolkit.TrigonometricValues

@[expose] public section
noncomputable section

/-! # Rubi section 5.3.6: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S5_3_6

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

end

section
open OSR OSR.Calculus OSR.Lp47AlgebraWeighted
variable {K : Type} [NontriviallyNormedField K] [CharZero K]
open Lean.Parser.Tactic
local syntax "project" simpArgs (location)? : tactic
macro_rules
  | `(tactic| project [$xs,*] $[$loc:location]?) => `(tactic| simp [$xs,*] $[$loc:location]?)

theorem atanSq_step (I : Interp K) : WeightedStep I rule32.conditions rule32.body rule32.integrals[0].2 _root_.OSR.Handoff.Lp55AngleProofs.Helpers.coeff := by
  intro env gs x u src
  have two : I.toInt? (2:K)=some 2 := by simpa using I.toInt?_cast 2
  have neg : I.toInt? (-1:K)=some (-1) := by simpa using I.toInt?_cast (-1)
  have ig := gs rule32.conditions[1] (by exact List.getElem_mem ..)
  obtain ⟨j,hj⟩ := ig.2
  change I.toInt? (env "p")=some j at hj
  have rel := gs rule32.conditions[0] (by exact List.getElem_mem ..)
  project [rule32,Cond.Holds,Defined,eval,two] at rel
  have dbl : I.toInt? (2*env "p")=some (2*j) := (I.toInt?_eq ..).2 (by rw [(I.toInt?_eq ..).1 hj];push_cast;ring)
  project [rule32,_root_.OSR.Handoff.Lp55AngleProofs.Helpers.coeff,weightedEnv,Defined,eval,two,neg,hj,dbl] at src ⊢
  have hx := src.1.1
  have eq : env "c" + env "d"*(x^2)⁻¹ = env "d"*(1 + env "a"^2*x^2)/(x^2) := by
    field_simp [hx]
    linear_combination x^2*rel
  have law := Toolkit.lp55AngleProofs_factor _ _ _ _ j eq src.1.2
  have Uok := fun (h : j<0) => (law.1 h).2
  have Xok := zpow_ne_zero j hx
  have D := fun (h : j<0) => (law.1 h).1
  have X2 := zpow_ne_zero (2*j) hx
  have xx : (x^2)^j = x^(2*j) := by rw [zpow_mul]; norm_num
  rw [xx] at law
  refine ⟨D,?_,?_⟩
  · exact by have angle := src.2; grind
  · rw [law.2]
    ring

theorem rule32_real : rule32.Holds .real := scaled (by decide) (atanSq_step .real)

theorem rule32_complex : rule32.Holds .complex := scaled (by decide) (atanSq_step .complex)

end

section
open OSR OSR.Calculus OSR.SymDeriv Filter Topology

end

end OSR.Rubi.S5_3_6

/-! ### Results that are linear combinations of integrals -/

namespace OSR.Rubi.S5_3_6

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule42_linear [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule42.conditions rule42.body rule42.result rule42.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule42, Conds, CondVal, Doms, Dom, val, withHoles, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, true_and, and_true,
    Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_zero] at hc hF ⊢
  generalize env "u" = u, env "n" = n, env "c" = c, env "a" = a, env "b" = b at *
  obtain ⟨H1, H2, H3, H4⟩ := hc
  obtain ⟨H5, H6⟩ := hF
  have ha1 : (a * c⁻¹ + b * x * c⁻¹)⁻¹ = c * (a + b * x)⁻¹ := by field_simp
  simp only [ha1]
  have hn1 : a * c⁻¹ + b * x * c⁻¹ ≠ 0 := by
    rw [show a * c⁻¹ + b * x * c⁻¹ = ((a + b * x)) / (c) by (field_simp)]
    exact div_ne_zero (H5) (H3)
  exact ⟨⟨⟨⟨H3, H3⟩, hn1⟩, H6⟩, trivial⟩

theorem rule42_fractional_real : rule42.HoldsF .real := rule42_linear Laws.real

theorem rule42_fractional_complex : rule42.HoldsF .complex := rule42_linear Laws.complex

end

end OSR.Rubi.S5_3_6
