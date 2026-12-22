module

public import OSR.Toolkit.LinearCombination
public import OSR.Calculus
public import OSR.Expr
public import OSR.Registry
public import OSR.Rubi.C7.S7_3_4.Stated2
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.SubstitutionRule

@[expose] public section
noncomputable section

/-! # Rubi section 7.3.4: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S7_3_4

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Rubi.Stated.Common Filter Topology

theorem rule162_v2fractional_real : CRule.HoldsFX rule162.heads rule162 .real :=
  ⟨by simp [Supported, rule162.heads], fun _ _ => antiderivRecHoldsF_self (by decide)⟩

theorem rule162_v2fractional_complex : CRule.HoldsFX rule162.heads rule162 .complex :=
  ⟨by simp [Supported, rule162.heads], fun _ _ => antiderivRecHoldsF_self (by decide)⟩

theorem rule163_v2fractional_real : CRule.HoldsFX rule163.heads rule163 .real :=
  ⟨by simp [Supported, rule163.heads], fun _ _ => antiderivRecHoldsF_self (by decide)⟩

theorem rule163_v2fractional_complex : CRule.HoldsFX rule163.heads rule163 .complex :=
  ⟨by simp [Supported, rule163.heads], fun _ _ => antiderivRecHoldsF_self (by decide)⟩

end

end OSR.Rubi.S7_3_4

/-! ### Results that are linear combinations of integrals -/

namespace OSR.Rubi.S7_3_4

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule117_linear [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule117.conditions rule117.body rule117.result rule117.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule117, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq,
    ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, true_and,
    and_true, Bool.false_eq_true, false_and, false_or, Int.reduceLT, zpow_ofNat, Int.cast_zero,
    IsEmpty.forall_iff] at hc hF ⊢
  generalize env "f" = f, env "m" = m, env "d" = d, env "e" = e, env "q" = q, env "a" = a,
      env "b" = b, env "c" = c, env "p" = p at *
  obtain ⟨⟨k1, rfl⟩, ⟨k2, rfl⟩, Hg1, -, H1, H2, H3, H4, H5, H6, H7⟩ := hc
  obtain ⟨⟨H8, H9⟩, H10, H11⟩ := hF
  have hp1 := L.int_pow (v := d + e * x ^ 2) (e := (k1 : 𝕜)) (r := (d + e
      * x ^ 2) ^ k1) k1 (L.pow.ne_zero _ _ H9)
      (by ring) (rfl)
  have hn1 : a + I.fn .arctanh (c * x)
      * b ≠ 0 := fun h => (L.pow.ne_zero _ _ H11) (by linear_combination h)
  have hp2 := L.int_pow (v := a + b * I.fn .arctanh (c
      * x)) (e := (k2 : 𝕜)) (r := (a + I.fn .arctanh (c * x) * b) ^ k2) k2 (L.pow.ne_zero _ _ H11)
      (by ring) (by
      rw [show a + b * I.fn .arctanh (c * x) = (a + I.fn .arctanh (c * x) * b) by ring, ])
  simp only [hp1.2, hp2.2]
  refine ⟨⟨⟨H10, hp2.1⟩, H8, hp1.1⟩, ?_⟩
  ring

theorem rule117_v2fractional_real : CRule.HoldsFX rule117.heads rule117 .real :=
  ⟨by simp [Supported, rule117.heads], fun E _ => rule117_linear (Laws.realWith E)⟩

theorem rule117_v2fractional_complex : CRule.HoldsFX rule117.heads rule117 .complex :=
  ⟨by simp [Supported, rule117.heads], fun E _ => rule117_linear (Laws.complexWith E)⟩

theorem rule118_linear [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule118.conditions rule118.body rule118.result rule118.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule118, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq,
    ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, true_and,
    and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const,
    zpow_neg, zpow_ofNat, pow_one, Int.cast_zero, IsEmpty.forall_iff] at hc hF ⊢
  generalize env "f" = f, env "m" = m, env "d" = d, env "e" = e, env "q" = q, env "a" = a,
      env "b" = b, env "c" = c, env "p" = p at *
  obtain ⟨⟨k1, rfl⟩, ⟨k2, rfl⟩, Hg1, -, H1, H2, H3, H4, H5, H6, H7⟩ := hc
  obtain ⟨⟨H8, H9⟩, ⟨H10, H11⟩, H12⟩ := hF
  have hp1 := L.int_pow (v := d + e * x ^ 2) (e := (k1 : 𝕜)) (r := (d + e
      * x ^ 2) ^ k1) k1 (L.pow.ne_zero _ _ H9)
      (by ring) (rfl)
  have hn1 : a + I.fn .arctanh (c * x)⁻¹
      * b ≠ 0 := fun h => (L.pow.ne_zero _ _ H12) (by linear_combination h)
  have hp2 := L.int_pow (v := a + b * I.fn .arctanh (c
      * x)⁻¹) (e := (k2 : 𝕜)) (r := (a + I.fn .arctanh (c * x)⁻¹
      * b) ^ k2) k2 (L.pow.ne_zero _ _ H12)
      (by ring) (by
      rw [show a + b * I.fn .arctanh (c * x)⁻¹ = (a + I.fn .arctanh (c * x)⁻¹ * b) by ring, ])
  simp only [hp1.2, hp2.2]
  refine ⟨⟨⟨⟨H10, H11⟩, hp2.1⟩, H8, hp1.1⟩, ?_⟩
  ring

theorem rule118_v2fractional_real : CRule.HoldsFX rule118.heads rule118 .real :=
  ⟨by simp [Supported, rule118.heads], fun E _ => rule118_linear (Laws.realWith E)⟩

theorem rule118_v2fractional_complex : CRule.HoldsFX rule118.heads rule118 .complex :=
  ⟨by simp [Supported, rule118.heads], fun E _ => rule118_linear (Laws.complexWith E)⟩

end

end OSR.Rubi.S7_3_4
