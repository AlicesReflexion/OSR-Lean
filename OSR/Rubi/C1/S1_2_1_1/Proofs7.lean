module

public import OSR.HeadSemantics
public import OSR.Rubi.C1.S1_2_1_1.Stated5
public import OSR.Toolkit.LinearCombinationHalves
public import OSR.Toolkit.LinearCombinationRoots
public import OSR.Toolkit.MathlibImports

@[expose] public section
noncomputable section

/-! # Rubi section 1.2.1.1: rules that RUBI chooses by a sign it cannot always decide -/

namespace OSR.Rubi.S1_2_1_1

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem listRule16_linear [CharZero 𝕜] (L : NearLaws I P) :
    AntiderivRecHoldsF I P "x" listRule16.conditions listRule16.body listRule16.result listRule16.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [listRule16, Conds, CondVal, CondF, Doms, Dom, val, withHoles, evalF, DefinedF,
    evalArgsF, DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_true,
    Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg,
    zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero] at hc hF ⊢
  have hc1 : I.ext.fn "r" [env "b", env "a", env "c"] ^ 2 =
      env "b" ^ 2 + -1 * 4 * env "a" * env "c" := by tauto
  have hc2 : I.ext.fn "r" [env "b", env "a", env "c"] ≠ 0 := by tauto
  have hc3 : env "c" ≠ 0 := by tauto
  have hd : env "a" + env "b" * x + env "c" * x ^ 2 ≠ 0 := by tauto
  have key : (env "b" * 2⁻¹ + -1 * I.ext.fn "r" [env "b", env "a", env "c"] * 2⁻¹ + env "c" * x) *
      (env "b" * 2⁻¹ + I.ext.fn "r" [env "b", env "a", env "c"] * 2⁻¹ + env "c" * x) =
        env "c" * (env "a" + env "b" * x + env "c" * x ^ 2) := by
    linear_combination -4⁻¹ * hc1
  have h1 := key ▸ mul_ne_zero hc3 hd
  have n1 := left_ne_zero_of_mul h1
  have n2 := right_ne_zero_of_mul h1
  have n3 : (env "a" + env "b" * x + env "c" * x ^ 2)⁻¹ = env "c" *
      ((env "b" * 2⁻¹ + -1 * I.ext.fn "r" [env "b", env "a", env "c"] * 2⁻¹ + env "c" * x) *
      (env "b" * 2⁻¹ + I.ext.fn "r" [env "b", env "a", env "c"] * 2⁻¹ + env "c" * x))⁻¹ := by
    rw [key]
    field_simp
  refine ⟨?_, ?_, ?_⟩
  · tauto
  · tauto
  · rw [n3, mul_inv]
    generalize I.ext.fn "r" [env "b", env "a", env "c"] = r at *
    have e : env "b" * 2⁻¹ + r * 2⁻¹ + env "c" * x =
        env "b" * 2⁻¹ + -1 * r * 2⁻¹ + env "c" * x + r := by ring
    rw [e] at n2 ⊢
    generalize env "b" * 2⁻¹ + -1 * r * 2⁻¹ + env "c" * x = A at *
    field_simp
    ring

theorem listRule16_v2fractional_real : CRule.HoldsFX listRule16.heads listRule16 .real :=
  ⟨by simp [Supported, listRule16.heads], fun E _ =>
    listRule16_linear (NearLaws.realWith E)⟩

theorem listRule16_v2fractional_complex : CRule.HoldsFX listRule16.heads listRule16 .complex :=
  ⟨by simp [Supported, listRule16.heads], fun E _ =>
    listRule16_linear (NearLaws.complexWith E)⟩

end

end OSR.Rubi.S1_2_1_1
