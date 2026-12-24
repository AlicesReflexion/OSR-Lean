module

public import OSR.Toolkit.LinearCombination
public import OSR.Calculus
public import OSR.Expr
public import OSR.FractionalPower.Functions
public import OSR.FractionalPower.RealCounterexample
public import OSR.FractionalPower.Semantics
public import OSR.FractionalPower.Toolkit
public import OSR.Interp
public import OSR.Registry
public import OSR.Rubi.C2.S2_3.Stated
public import OSR.Rubi.Stated.Common
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.Exponential
public import OSR.Toolkit.Statements
public import OSRTest.Calculus

@[expose] public section
noncomputable section

/-! # Rubi section 2.3: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S2_3

section
open OSR OSR.Calculus Filter Topology

end

section
open OSR OSR.Calculus Filter Topology

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 2.3 #88: rewriting as the same integral. -/
theorem rubi23r88_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" rule110.conditions
      rule110.body rule110.result
      rule110.integrals := by
  intro env _ t hF
  simp [rule110, CondF, DefinedF, evalF, recEnv] at hF ⊢
  generalize env "A" = A, env "B" = B, env "C" = C, env "F" = F, env "a" = a, env "b" = b, env
    "c" = c, env "d" = d, env "e" = e, env "f" = f, env "g" = g, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  tauto

theorem rule110_fractional_real : rule110.HoldsF .real :=
  rubi23r88_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rule110_fractional_complex : rule110.HoldsF .complex :=
  rubi23r88_holdsF Interp.complex PowerExt.complex PowerCalc.complex

/-- 2.3 #89: rewriting as the same integral. -/
theorem rubi23r89_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" rule111.conditions
      rule111.body rule111.result
      rule111.integrals := by
  intro env _ t hF
  simp [rule111, CondF, DefinedF, evalF, recEnv] at hF ⊢
  generalize env "A" = A, env "C" = C, env "F" = F, env "a" = a, env "b" = b, env "c" = c, env
    "d" = d, env "e" = e, env "f" = f, env "g" = g, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  tauto

theorem rule111_fractional_real : rule111.HoldsF .real :=
  rubi23r89_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rule111_fractional_complex : rule111.HoldsF .complex :=
  rubi23r89_holdsF Interp.complex PowerExt.complex PowerCalc.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower RealCounterexample

end

end OSR.Rubi.S2_3

/-! ### Results that are linear combinations of integrals -/

namespace OSR.Rubi.S2_3

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem listRule61_linear [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" listRule61.conditions listRule61.body listRule61.result listRule61.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [listRule61, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, true_and, and_true, Bool.and_false, Bool.false_eq_true,
    false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "F" = F, env "v0" = v0, env "v1" = v1, env "c" = c at *
  obtain ⟨H1, H2, H3, H4, H5⟩ := hc
  obtain ⟨H6, ⟨H7, H8⟩, H9⟩ := hF
  have hp1 := L.shift (v := F) (e := -1 * (v0 + v1 * x)) (r := (P.pow F (v0 + v1
      * x))⁻¹) (-1) 0 H7 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp2 := L.shift (v := F) (e := 2 * (v0 + v1 * x)) (r := P.pow F (v0 + v1 * x) ^ 2) 2 0 H7 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, mul_one])
  simp only [hp1.2, hp2.2] at H9 ⊢
  have hx1 : P.pow F (v0 + v1 * x) ≠ 0 := (L.pow_ne H7)
  have hn1 : P.pow F (v0 + v1 * x) ^ 2 * b + P.pow F (v0 + v1 * x) * a + c ≠ 0 := fun h => H9 (by
    rw [show a + b * P.pow F (v0 + v1 * x) + c * (P.pow F (v0 + v1 * x))⁻¹ = (P.pow F (v0 + v1
        * x) ^ 2 * b + P.pow F (v0 + v1 * x) * a + c) * (1 / P.pow F (v0 + v1
        * x)) by (generalize P.pow F (v0 + v1 * x) = X1 at *; field_simp; ring), h, zero_mul])
  have hn2 : c + a * P.pow F (v0 + v1 * x) + b * P.pow F (v0 + v1
      * x) ^ 2 ≠ 0 := fun h => hn1 (by linear_combination h)
  refine ⟨⟨⟨H6, H7⟩, ⟨H7, hp2.1⟩, hn2⟩, ?_⟩
  generalize P.pow F (v0 + v1 * x) = X1 at *
  generalize I.ext.fn "u" [x] = X2 at *
  generalize eD1 : c + a * X1 + b * X1 ^ 2 = D1 at *
  generalize eD2 : a + b * X1 + c * X1⁻¹ = D2 at *
  field_simp
  subst eD1 eD2
  field_simp
  ring

theorem listRule61_v2fractional_real : CRule.HoldsFX listRule61.heads listRule61 .real :=
  ⟨by simp [Supported, listRule61.heads], fun E _ => listRule61_linear (Laws.realWith E)⟩

theorem listRule61_v2fractional_complex : CRule.HoldsFX listRule61.heads listRule61 .complex :=
  ⟨by simp [Supported, listRule61.heads], fun E _ => listRule61_linear (Laws.complexWith E)⟩

end

end OSR.Rubi.S2_3
