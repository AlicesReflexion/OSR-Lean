module

public import OSR.Toolkit.LinearCombination
public import OSR.Calculus
public import OSR.Expr
public import OSR.Registry
public import OSR.Rubi.C1.S1_1_1_1.Stated4
public import OSR.Toolkit.MathlibImports

@[expose] public section
noncomputable section

/-! # Rubi section 1.1.1.1: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S1_1_1_1

end OSR.Rubi.S1_1_1_1

/-! ### Results that are linear combinations of integrals -/

namespace OSR.Rubi.S1_1_1_1

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule7_linear [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule7.conditions rule7.body rule7.result rule7.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule7, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, true_and, and_true, Bool.false_eq_true, false_and, false_or,
    Int.cast_zero] at hc hF ⊢
  generalize env "a" = a, env "b" = b at *
  obtain ⟨H1, H2⟩ := hc
  obtain ⟨H3, ⟨⟨H4, H5⟩, H6⟩, H7, H8⟩ := hF
  have hp1 := L.shift (v := (a + b)
      * I.ext.fn "v" [x] + I.ext.fn "w" [x]) (e := I.ext.fn "p" [x]) (r := P.pow (a
      * I.ext.fn "v" [x] + b
      * I.ext.fn "v" [x] + I.ext.fn "w" [x]) (I.ext.fn "p" [x])) 1 0 H8 (by ring)
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  simp only [hp1.2, and_true]
  exact ⟨H3, ⟨H5, H6⟩, H7, hp1.1⟩

theorem rule7_v2fractional_real : CRule.HoldsFX rule7.heads rule7 .real :=
  ⟨by simp [Supported, rule7.heads], fun E _ => rule7_linear (Laws.realWith E)⟩

theorem rule7_v2fractional_complex : CRule.HoldsFX rule7.heads rule7 .complex :=
  ⟨by simp [Supported, rule7.heads], fun E _ => rule7_linear (Laws.complexWith E)⟩

theorem rule8_linear [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule8.conditions rule8.body rule8.result rule8.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule8, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, true_and, and_true, Bool.false_eq_true, false_and, false_or,
    Int.cast_zero] at hc hF ⊢
  generalize env "p" = p at *
  obtain ⟨-, -, H1⟩ := hc
  obtain ⟨H2, H3, H4⟩ := hF
  exact ⟨H2, H3, H4⟩

theorem rule8_v2fractional_real : CRule.HoldsFX rule8.heads rule8 .real :=
  ⟨by simp [Supported, rule8.heads, Heads.polyQ], fun E _ => rule8_linear (Laws.realWith E)⟩

theorem rule8_v2fractional_complex : CRule.HoldsFX rule8.heads rule8 .complex :=
  ⟨by simp [Supported, rule8.heads, Heads.polyQ], fun E _ => rule8_linear (Laws.complexWith E)⟩

theorem rule10_linear [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule10.conditions rule10.body rule10.result rule10.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule10, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false,
    Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg,
    zpow_ofNat, pow_one, Int.cast_one, Int.cast_zero] at hc hF ⊢
  generalize env "e" = e, env "m" = m, env "r" = r, env "p" = p at *
  obtain ⟨-, ⟨k1, rfl⟩, ⟨k2, rfl⟩, Hg1, H1, H2, H3⟩ := hc
  obtain ⟨⟨H4, H5⟩, ⟨H6, H7⟩, H8⟩ := hF
  have hp1 := L.int_pow (v := x) (e := (k2 : 𝕜)) (r := x ^ k2) k2 (L.pow.ne_zero _ _ H6)
      (by ring) (rfl)
  have hp2 := L.int_pow (v := e) (e := (k1 : 𝕜) * (k2 : 𝕜)) (r := e ^ (k1 * k2)) (k1 * k2) (H1)
      (by push_cast; ring) (rfl)
  have hb1 : (e * x) ^ (k1 * k2) = e ^ (k1 * k2) * x ^ (k1 * k2) := by
    rw [show e * x = e * x by ring, mul_zpow]
  have hp3 := L.shift (v := e * x) (e := m + (k1 : 𝕜) * (k2 : 𝕜)) (r := P.pow (e * x) m
      * (e ^ (k1 * k2) * x ^ (k1 * k2))) 1 (k1 * k2) H5 rfl
      (by push_cast; ring) (by rw [hb1]; simp only [zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2, hp3.2] at H8 ⊢
  have hz1 : (x ^ k2) ^ k1 = x ^ (k1 * k2) := by
    rw [← zpow_mul, show k2 * k1 = k1 * k2 by ring]
  have hn1 : I.ext.fn "Px" [x] ≠ 0 := fun h => (L.pow.ne_zero _ _ H8) (by linear_combination x ^ k2 * h)
  have hp4 := L.int_pow (v := x ^ k2 * I.ext.fn "Px" [x]) (e := (k1 : 𝕜)) (r := x ^ (k1 * k2)
      * I.ext.fn "Px" [x] ^ k1) k1 (L.pow.ne_zero _ _ H8)
      (by ring) (by
      rw [show x ^ k2 * I.ext.fn "Px" [x] = x ^ k2 * I.ext.fn "Px" [x] by ring, mul_zpow, hz1])
  have hp5 := L.int_pow (v := I.ext.fn "Px" [x]) (e := (k1 : 𝕜)) (r := I.ext.fn "Px" [x] ^ k1) k1 (hn1)
      (by ring) (rfl)
  simp only [hp4.2, hp5.2]
  refine ⟨⟨⟨H4, hp3.1⟩, H7, hp5.1⟩, ⟨hp2.1, (zpow_ne_zero (k1 * k2) H1)⟩, ?_⟩
  have hx1 : e ^ (k1 * k2) ≠ 0 := (zpow_ne_zero (k1 * k2) H1)
  generalize I.ext.fn "Px" [x] = X1 at *
  generalize P.pow (e * x) m = X2 at *
  generalize x ^ k2 = X3 at *
  generalize e ^ (k1 * k2) = X4 at *
  generalize x ^ (k1 * k2) = X5 at *
  generalize X1 ^ k1 = X6 at *
  generalize I.ext.fn "u" [x] = X7 at *
  field_simp

theorem rule10_v2fractional_real : CRule.HoldsFX rule10.heads rule10 .real :=
  ⟨by simp [Supported, rule10.heads, Heads.polyQ], fun E _ => rule10_linear (Laws.realWith E)⟩

theorem rule10_v2fractional_complex : CRule.HoldsFX rule10.heads rule10 .complex :=
  ⟨by simp [Supported, rule10.heads, Heads.polyQ], fun E _ => rule10_linear (Laws.complexWith E)⟩

end

end OSR.Rubi.S1_1_1_1
