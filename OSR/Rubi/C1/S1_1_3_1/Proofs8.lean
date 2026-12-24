module

public import OSR.Toolkit.LinearCombinationNear
public import OSR.Toolkit.LinearCombinationRoots
public import OSR.Toolkit.LinearCombination
public import OSR.Calculus
public import OSR.Expr
public import OSR.Registry
public import OSR.Rubi.C1.S1_1_3_1.Stated5
public import OSR.Toolkit.MathlibImports

@[expose] public section
noncomputable section

/-! # Rubi section 1.1.3.1: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S1_1_3_1

end OSR.Rubi.S1_1_3_1

/-! ### Results that are linear combinations of integrals -/

namespace OSR.Rubi.S1_1_3_1

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule14_linear [CharZero 𝕜] (L : NearLaws I P) :
    AntiderivRecHoldsF I P "x" rule14.conditions rule14.body rule14.result rule14.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule14, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_true,
    Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg,
    zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "n" = n at *
  obtain ⟨⟨k, hk⟩, -, ⟨⟨-, hab⟩, hrt⟩, ⟨hs, hs0⟩, ha, hb, -⟩ := hc
  have hab0 : a * b⁻¹ ≠ 0 := fun h =>
    hrt (pow_eq_zero_iff two_ne_zero |>.1 (by rw [L.root_sq _ hab, h]))
  obtain ⟨h1, h2⟩ := hF
  have hx := L.pow.ne_zero _ _ h1
  have h3 := L.root_pow _ 4⁻¹ hab hab0
  have h4 := L.pow_root h3 4 (by norm_num)
  have p1 := L.int_pow (v := x) (e := n * 4⁻¹) k hx hk rfl
  have p2 := L.int_pow (v := x) (e := n * 2⁻¹) (r := (x ^ k) ^ (2 : ℕ)) (k * 2) hx
    (by push_cast; linear_combination 2 * hk) (by rw [zpow_mul]; exact_mod_cast rfl)
  have p4 := L.int_pow (v := x) (e := n) (r := (x ^ k) ^ 4) (k * 4) hx
    (by push_cast; linear_combination 4 * hk) (by rw [zpow_mul]; exact_mod_cast rfl)
  have h5 := L.root_ofNat 2
  have h6 := L.root_sq _ h5
  have h7 := L.pow_ne h3
  have hq := L.root_ne h5 two_ne_zero
  have hy := zpow_ne_zero k hx
  have h8 : a = b * P.pow (a * b⁻¹) 4⁻¹ ^ 4 := by rw [h4]; field_simp
  rw [p4.2] at h2
  rw [p1.2, p2.2, p4.2]
  generalize I.ext.fn "s" [a, b] = s at *
  generalize P.pow (a * b⁻¹) 4⁻¹ = r at *
  generalize I.root 2 2 = q at *
  generalize x ^ k = y at *
  have key : ((s * r) ^ 2 + -1 * q * (s * r) * s * y + s ^ 2 * y ^ 2) *
      ((s * r) ^ 2 + q * (s * r) * s * y + s ^ 2 * y ^ 2) * b = s ^ 4 * (a + b * y ^ 4) := by
    linear_combination -b * (s * r) ^ 2 * (s * y) ^ 2 * h6 - s ^ 4 * h8
  have h9 := left_ne_zero_of_mul (key ▸ mul_ne_zero (pow_ne_zero 4 hs0) h2)
  obtain ⟨h10, h11⟩ := mul_ne_zero_iff.1 h9
  have hd := mul_ne_zero (mul_ne_zero two_ne_zero hq) ha
  have hr : (¬b = 0 ∧ ((∃ n : ℤ,
      (4⁻¹ : 𝕜) = n ∧ (n < 0 → ¬a * b⁻¹ = 0)) ∨ P.powDefined (a * b⁻¹) 4⁻¹)) := ⟨hb, Or.inr h3⟩
  refine ⟨⟨⟨⟨⟨h5, hs, hr⟩, hs, p1.1⟩, ⟨⟨⟨hs, hr⟩, ⟨⟨h5, hs, hr⟩, hs⟩, p1.1⟩, hs, p2.1⟩, h10⟩,
    ⟨⟨h5, hs, hr⟩, hs, p1.1⟩, ⟨⟨⟨hs, hr⟩, ⟨⟨h5, hs, hr⟩, hs⟩, p1.1⟩, hs, p2.1⟩, h11⟩,
    ⟨⟨⟨hs, hr⟩, h5, hd⟩, ⟨hs, hr⟩, h5, hd⟩, ?_⟩
  have e2 : a + b * y ^ 4 = ((s * r) ^ 2 + -1 * q * (s * r) * s * y + s ^ 2 * y ^ 2) *
      ((s * r) ^ 2 + q * (s * r) * s * y + s ^ 2 * y ^ 2) * b / s ^ 4 := by
    rw [key]; field_simp
  rw [e2]
  generalize eA : (s * r) ^ 2 + -1 * q * (s * r) * s * y + s ^ 2 * y ^ 2 = A at *
  generalize eB : (s * r) ^ 2 + q * (s * r) * s * y + s ^ 2 * y ^ 2 = B at *
  field_simp
  rw [← eA, ← eB]
  linear_combination -2 * q * s ^ 2 * h8

theorem rule14_v2fractional_real : CRule.HoldsFX rule14.heads rule14 .real :=
  ⟨by simp [Supported, rule14.heads], fun E _ => rule14_linear (NearLaws.realWith E)⟩

theorem rule14_v2fractional_complex : CRule.HoldsFX rule14.heads rule14 .complex :=
  ⟨by simp [Supported, rule14.heads], fun E _ => rule14_linear (NearLaws.complexWith E)⟩

end

end OSR.Rubi.S1_1_3_1
