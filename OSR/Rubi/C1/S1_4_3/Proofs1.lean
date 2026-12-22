module

public import OSR.Toolkit.LinearCombination
public import Mathlib.Analysis.Real.Pi.Bounds
public import OSR.Calculus
public import OSR.IntegrationFindings
public import OSR.Interp
public import OSR.Registry
public import OSR.Rewrite
public import OSR.Rubi.C1.S1.Lemmas
public import OSR.Rubi.C1.S1_4_3.Stated
public import OSR.Rule
public import OSR.SymDeriv
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.SubstitutionRule
public import OSR.Toolkit.ComplexSquareRoots
public import OSR.Toolkit.IntegerLiterals
public import OSR.Toolkit.Statements

@[expose] public section
noncomputable section

/-! # Rubi section 1.4.3: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S1_4_3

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
open Calculus

/-- RUBI 1.4.3, Toolkit.Statements.Helpers.integrationRecovered_source rule 12 (OSR legacy ID). -/
def rule12_source : CRule := { rule12 with
  id := "integration.source_1_4_3_r12"
  legacyId := some "rubi:1 Algebraic functions/1.4 Miscellaneous/1.4.3 Miscellaneous algebraic functions:12"
  priority := 102580
  description := "RUBI 1.4.3, source rule 12 (OSR legacy ID)"
  provenance := Toolkit.Statements.Helpers.integrationRecovered_source "rubi:1 Algebraic functions/1.4 Miscellaneous/1.4.3 Miscellaneous algebraic functions:12"
    "1 Algebraic functions/1.4 Miscellaneous/1.4.3 Miscellaneous algebraic functions.m#12" "61e9c18ea248061cd83c67882f7c91a73cef912d",
  conditions := OSR.Rubi.S1_4_3.rule12.conditions ++
    [.ne (.var "h") (.int 0), .ne (.var "e") (.int 0), .ne (.var "f") (.int 0), .ne (.var "b") (.int 0), .ne (.var "c") (.int 0)] }

end

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Rubi.Stated.Common Filter Topology

theorem rule18_miscellaneous_fractional_real : rule18_miscellaneous.HoldsF .real :=
  antiderivRecHoldsF_self (by decide)

theorem rule18_miscellaneous_fractional_complex : rule18_miscellaneous.HoldsF .complex :=
  antiderivRecHoldsF_self (by decide)

end

end OSR.Rubi.S1_4_3

/-! ### Results that are linear combinations of integrals -/

namespace OSR.Rubi.S1_4_3

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule27_miscellaneous_linear [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule27_miscellaneous.conditions rule27_miscellaneous.body rule27_miscellaneous.result rule27_miscellaneous.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule27_miscellaneous, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed,
    String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self,
    ite_true, true_and, and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, zpow_ofNat, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff] at hc hF ⊢
  generalize env "w0" = w0, env "w1" = w1, env "w2" = w2, env "m" = m, env "u0" = u0,
      env "u1" = u1, env "f" = f, env "j" = j, env "k" = k, env "v0" = v0, env "v1" = v1,
      env "v2" = v2, env "n" = n at *
  obtain ⟨hq1, H1, H2, -, H3, -, H4, H5, H6, H7⟩ := hc
  have hn1 : -(f ^ 2 * k ^ 2) ≠ 0 := by
    rw [show -(f ^ 2 * k ^ 2) = (-1) * f ^ 2 * k ^ 2 by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ H5)) (pow_ne_zero _ H6)
  obtain rfl : v2 = -u1 ^ 2 / -(f ^ 2 * k ^ 2) := (eq_div_iff (hn1)).2 (by linear_combination hq1)
  obtain ⟨H8, H9, H10⟩ := hF
  have hp1 := L.shift (v := u0 + u1 * x + f * j + f * k * I.root (v0 + v1 * x + -u1 ^ 2 / -(f ^ 2
      * k ^ 2) * x ^ 2) 2) (e := n) (r := P.pow (u0 + u1 * x + f * (j + k * I.root (v0 + v1
      * x + -u1 ^ 2 / -(f ^ 2 * k ^ 2) * x ^ 2) 2)) n) 1 0 H10 (by ring)
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  simp only [hp1.2, and_true]
  exact ⟨H8, H9, hp1.1⟩

theorem rule27_miscellaneous_fractional_real : rule27_miscellaneous.HoldsF .real := rule27_miscellaneous_linear Laws.real

theorem rule27_miscellaneous_fractional_complex : rule27_miscellaneous.HoldsF .complex := rule27_miscellaneous_linear Laws.complex

end

end OSR.Rubi.S1_4_3
