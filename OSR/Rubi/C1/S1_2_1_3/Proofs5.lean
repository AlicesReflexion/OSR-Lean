module

public import OSR.Toolkit.LinearCombination
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Basic.Real.Sign
public import OSR.Calculus
public import OSR.FractionalPower.Semantics
public import OSR.FractionalPower.Toolkit
public import OSR.IntegrationFindings
public import OSR.IntegrationNum1.Provenance
public import OSR.Interp
public import OSR.Registry
public import OSR.Rubi.C1.S1_2_1_3.Stated
public import OSR.Rubi.Stated.Common
public import OSR.Rule
public import OSR.SymDeriv
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.Algebraic
public import OSR.Toolkit.General
public import OSR.Toolkit.LiteralSubstitution

@[expose] public section
noncomputable section

/-! # Rubi section 1.2.1.3: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S1_2_1_3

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
open OSR.Lp47AlgebraWeighted (WeightedStep weightedEnv single scaled)
open OSR.Lp49AlgebraKernels (split_quadratic sumlaw)
open OSR.Lp48AlgebraKernels (proportional)

omit [CharZero 𝕜] in
theorem rubi1213r174_holdsF (I : Interp 𝕜) (P : PowerExt I) :
    AntiderivRecHoldsF I P "x" rule114.conditions rule114.body
      rule114.result rule114.integrals := by
  intro env _ t source
  simpa [rule114, DefinedF, evalF, recEnv] using source

theorem rule114_fractional_real : rule114.HoldsF .real :=
  rubi1213r174_holdsF Interp.real PowerExt.real

theorem rule114_fractional_complex : rule114.HoldsF .complex :=
  rubi1213r174_holdsF Interp.complex PowerExt.complex

omit [CharZero 𝕜] in
theorem rubi1213r174_holds (I : Interp 𝕜) :
    AntiderivRecHolds I "x" rule114.conditions rule114.body
      rule114.result rule114.integrals := by
  intro env _ t source
  simpa [rule114, Defined, eval, recEnv] using source

theorem rule114_real : rule114.Holds .real :=
  rubi1213r174_holds Interp.real

theorem rule114_complex : rule114.Holds .complex :=
  rubi1213r174_holds Interp.complex

omit [CharZero 𝕜] in
theorem rubi1213r177_holdsF (I : Interp 𝕜) (P : PowerExt I) :
    AntiderivRecHoldsF I P "x" rule117.conditions rule117.body
      rule117.result rule117.integrals := by
  intro env _ t source
  simpa [rule117, DefinedF, evalF, recEnv] using source

theorem rule117_fractional_real : rule117.HoldsF .real :=
  rubi1213r177_holdsF Interp.real PowerExt.real

theorem rule117_fractional_complex : rule117.HoldsF .complex :=
  rubi1213r177_holdsF Interp.complex PowerExt.complex

omit [CharZero 𝕜] in
theorem rubi1213r177_holds (I : Interp 𝕜) :
    AntiderivRecHolds I "x" rule117.conditions rule117.body
      rule117.result rule117.integrals := by
  intro env _ t source
  simpa [rule117, Defined, eval, recEnv] using source

theorem rule117_real : rule117.Holds .real :=
  rubi1213r177_holds Interp.real

theorem rule117_complex : rule117.Holds .complex :=
  rubi1213r177_holds Interp.complex

end

/-! Rules that only undo a linear substitution. -/

section

open OSR OSR.Calculus OSR.FractionalPower

theorem rule118_fractional_real : CRule.HoldsF rule118 .real :=
  antiderivSubstHoldsF_linear PowerCalc.real "u0" "u1" rfl rfl (List.mem_of_getElem? (i := 1) rfl)

theorem rule118_fractional_complex : CRule.HoldsF rule118 .complex :=
  antiderivSubstHoldsF_linear PowerCalc.complex "u0" "u1" rfl rfl (List.mem_of_getElem? (i := 1) rfl)

end

end OSR.Rubi.S1_2_1_3

/-! ### Results that are linear combinations of integrals -/

namespace OSR.Rubi.S1_2_1_3

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule112_linear [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule112.conditions rule112.body rule112.result rule112.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule112, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq,
    ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, true_and,
    and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero] at hc hF ⊢
  generalize env "f" = f, env "g" = g, env "n" = n, env "d" = d, env "e" = e, env "a" = a,
      env "b" = b, env "c" = c at *
  obtain ⟨⟨k1, hi1⟩, H1, H2, H3, H4, H5⟩ := hc
  obtain rfl : n = (k1 : 𝕜) - 1 / 2 := by linear_combination hi1
  obtain ⟨H6, H7, H8⟩ := hF
  have hr1 := L.root_of_half _ _ k1 H6 (by ring)
  have hz1 : (f + g * x) ^ (k1 - 1) = (f + g * x) ^ k1 * (f + g
      * x)⁻¹ := zpow_shift (n := k1) (L.pow.ne_zero _ _ H6) 1 (-1) (by ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hb1 : (f + g * x) ^ (k1 - 1) = (f + g * x) ^ k1 * (f + g * x)⁻¹ := hz1
  have hp1 := L.half_pow (v := f + g * x) (e := (k1 : 𝕜) - 1 / 2) (r := I.root (f + g * x) 2
      * ((f + g * x) ^ k1 * (f + g * x)⁻¹)) (k1 - 1) H6
      (by push_cast; ring) (by rw [hb1])
  have hp2 := L.int_pow (v := f + g * x) (e := (k1 : 𝕜) - 1 / 2 + 1 * 2⁻¹) (r := (f + g
      * x) ^ k1) k1 ((L.pow.ne_zero _ _ H6))
      (by ring) (rfl)
  simp only [hp1.2, hp2.2]
  have hn1 : I.root (a + b * x + c * x ^ 2) 2 ≠ 0 := fun h => H8 (by linear_combination (d + e
      * x) * h)
  have hn2 : I.root (f + g * x) 2 * I.root (a + b * x + c * x ^ 2) 2 ≠ 0 := by
    rw [show I.root (f + g * x) 2 * I.root (a + b * x + c * x ^ 2) 2 = I.root (a + b * x + c
        * x ^ 2) 2 * I.root (f + g * x) 2 by ring]
    exact mul_ne_zero (hn1) ((L.root_ne hr1 (L.pow.ne_zero _ _ H6)))
  have hn3 : d + e * x ≠ 0 := fun h => H8 (by linear_combination I.root (a + b * x + c * x ^ 2) 2
      * h)
  have hn4 : d + e * x ≠ 0 := fun h => hn3 (by linear_combination h)
  refine ⟨⟨⟨⟨hr1, H7⟩, hn2⟩, hp2.1, hn4⟩, ?_⟩
  have hx1 : I.root (f + g * x) 2 ≠ 0 := (L.root_ne hr1 (L.pow.ne_zero _ _ H6))
  have hx2 : f + g * x ≠ 0 := (L.pow.ne_zero _ _ H6)
  have hs1 := L.root_sq _ hr1
  generalize I.root (f + g * x) 2 = X1 at *
  generalize (f + g * x) ^ k1 = X2 at *
  generalize I.root (a + b * x + c * x ^ 2) 2 = X3 at *
  obtain rfl : f = -(g * x) + X1 ^ 2 := by linear_combination -hs1
  generalize eD1 : d + e * x = D1 at *
  generalize eD2 : (-(g * x) + X1 ^ 2) + g * x = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rule112_fractional_real : rule112.HoldsF .real := rule112_linear Laws.real

theorem rule112_fractional_complex : rule112.HoldsF .complex := rule112_linear Laws.complex

end

end OSR.Rubi.S1_2_1_3
