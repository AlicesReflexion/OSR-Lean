module

public import OSR.Toolkit.LinearCombinationNear
public import OSR.Toolkit.LinearCombination
public import OSR.Toolkit.WeakerConditions
public import Mathlib.Analysis.Real.Pi.Bounds
public import OSR.Calculus
public import OSR.Expr
public import OSR.FractionalPower.Functions
public import OSR.FractionalPower.InverseFunctions
public import OSR.FractionalPower.RealCounterexample
public import OSR.FractionalPower.Semantics
public import OSR.FractionalPower.Toolkit
public import OSR.IntegrationFindings
public import OSR.Interp
public import OSR.Registry
public import OSR.Rewrite
public import OSR.Rubi.C1.S1.Lemmas
public import OSR.Rubi.C1.S1_2_1_4List.Stated
public import OSR.Rubi.Stated.Common
public import OSR.Rule
public import OSR.SymDeriv
public import OSR.Toolkit.Algebraic
public import OSR.Toolkit.ComplexSquareRoots
public import OSR.Toolkit.General
public import OSR.Toolkit.IntegerLiterals
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.ReductionFormula
public import OSR.Toolkit.Statements
public import OSRTest.Calculus

@[expose] public section
noncomputable section

/-! # Rubi section 1.2.1.4List: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S1_2_1_4List

section

open OSR OSR.Calculus OSR.SymDeriv Filter Topology

end

section

open OSR OSR.Calculus OSR.SymDeriv Filter Topology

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

local macro "real_near" h:ident : tactic =>
  `(tactic| (obtain ⟨⟨_, _, _⟩, _, _, _, _⟩ := $h
             (repeat' apply And.intro) <;> first
              | nlinarith
              | exact Or.inl (real_root_ne (by nlinarith))
              | exact Or.inl (by nlinarith)
              | positivity))

end

section

open OSR OSR.Calculus OSR.FractionalPower RealCounterexample

local macro "real_near" h:ident : tactic =>
  `(tactic| (obtain ⟨⟨_, _, _⟩, _, _, _, _⟩ := $h
             (repeat' apply And.intro) <;> first
              | nlinarith
              | exact Or.inl (real_root_ne (by nlinarith))
              | exact Or.inl (by nlinarith)
              | positivity))

end

section

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

variable [CharZero 𝕜]

/-- 1.2.1.4 #38: rewriting as the same integral. -/
theorem rubi1214r38_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" listRule38.conditions
      listRule38.body listRule38.result
      listRule38.integrals := by
  intro env _ t hF
  simp [listRule38, CondF, DefinedF, evalF, recEnv] at hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "g" = g, env "m" = m, env "n" = n, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  tauto

theorem listRule38_fractional_real : listRule38.HoldsF .real :=
  rubi1214r38_holdsF Interp.real PowerExt.real PowerCalc.real

theorem listRule38_fractional_complex : listRule38.HoldsF .complex :=
  rubi1214r38_holdsF Interp.complex PowerExt.complex PowerCalc.complex

/-- 1.2.1.4 #40: rewriting as the same integral. -/
theorem rubi1214r40_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" listRule40.conditions
      listRule40.body listRule40.result
      listRule40.integrals := by
  intro env _ t hF
  simp [listRule40, CondF, DefinedF, evalF, recEnv] at hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "g" = g, env
    "m" = m, env "n" = n, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  tauto

theorem listRule40_fractional_real : listRule40.HoldsF .real :=
  rubi1214r40_holdsF Interp.real PowerExt.real PowerCalc.real

theorem listRule40_fractional_complex : listRule40.HoldsF .complex :=
  rubi1214r40_holdsF Interp.complex PowerExt.complex PowerCalc.complex

end

section

open OSR OSR.Calculus

end

section

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

variable [CharZero 𝕜]

end

section

open OSR OSR.Calculus

end

section

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

variable [CharZero 𝕜]

end

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

end

end OSR.Rubi.S1_2_1_4List

/-! ## Rules proved by a record with the same or weaker conditions -/

/-! ### Results that are linear combinations of integrals -/

namespace OSR.Rubi.S1_2_1_4List

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem listRule44_linear [CharZero 𝕜] (L : NearLaws I P) :
    AntiderivRecHoldsF I P "x" listRule44.conditions listRule44.body listRule44.result listRule44.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [listRule44, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq,
    ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, true_and,
    and_true, Bool.and_false, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_zero,
    IsEmpty.forall_iff] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "m" = m, env "f" = f, env "g" = g, env "n" = n,
      env "a" = a, env "c" = c, env "p" = p at *
  obtain ⟨H1, hq1, -, Hg1, Hg2, -, -, H2, H3, H4, H5, H6⟩ := hc
  have hn1 : e ^ 2 ≠ 0 := by
    rw [show e ^ 2 = e ^ 2 by ring]
    exact pow_ne_zero _ H2
  obtain rfl : a = -(c * d ^ 2) / e ^ 2 := (eq_div_iff (hn1)).2 (by linear_combination hq1)
  obtain ⟨⟨H7, H8⟩, H9⟩ := hF
  have hs_1 : -(c * d ^ 2) / e ^ 2 + c * x ^ 2 = (-(c * d ^ 2) / e ^ 2 * d⁻¹ + c * e⁻¹ * x)
      * (d + e * x) := by field_simp; ring
  have hc_1 : (∃ k : ℤ, p = k) ∨ (I.lt 0 (-(c * d) / e ^ 2) ∧ I.lt 0 d) := by
    refine Or.inr ⟨?_, ?_⟩
    · rw [show -(c * d) / e ^ 2 = (-(c * d ^ 2) / e ^ 2) * d⁻¹ by (field_simp)]
      exact (L.lt_mul _ _ Hg1 (L.lt_inv _ Hg2))
    · exact Hg2
  have hj1 := L.conj (-(c * d ^ 2) / e ^ 2 * d⁻¹ + c * e⁻¹ * x) (d + e * x) (-(c
      * d) / e ^ 2) d p hc_1 (by field_simp; ring)
  have hj1d := hj1.1.1 (by rw [← hs_1]; exact H9)
  have hp1 : P.powDefined (-(c * d ^ 2) / e ^ 2 + c * x ^ 2) p ∧ P.pow (-(c * d ^ 2) / e ^ 2 + c
      * x ^ 2) p = P.pow (-(c * d ^ 2) / e ^ 2 * d⁻¹ + c * e⁻¹ * x) p * P.pow (d + e * x) p :=
      ⟨H9, by rw [hs_1, hj1.2 (by rw [← hs_1]; exact H9)]⟩
  have hp2 := L.shift₂ (v := d + e * x) (e := m + p) (r := P.pow (d + e * x) m * P.pow (d + e
      * x) p) 1 1 0 H7 hj1d.2
      rfl (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  simp only [hp1.2, hp2.2]
  refine ⟨⟨⟨hp2.1, H8⟩, ⟨(L.root_of_pos _ Hg2).2, H2⟩, hj1d.1⟩, ?_⟩
  ring

theorem listRule44_fractional_real : listRule44.HoldsF .real := listRule44_linear NearLaws.real

theorem listRule44_fractional_complex : listRule44.HoldsF .complex := listRule44_linear NearLaws.complex

end

end OSR.Rubi.S1_2_1_4List
