module

public import OSR.Toolkit.LinearCombination
public import OSR.Calculus
public import OSR.Expr
public import OSR.Registry
public import OSR.Rubi.C3.S3_1_4.Stated2
public import OSR.Toolkit.MathlibImports

@[expose] public section
noncomputable section

/-! # Rubi section 3.1.4: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S3_1_4

end OSR.Rubi.S3_1_4

/-! ### Results that are linear combinations of integrals -/

namespace OSR.Rubi.S3_1_4

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule27_linear [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule27.conditions rule27.body rule27.result rule27.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule27, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, true_and, and_true,
    Bool.false_eq_true, false_and, false_or, Int.cast_zero] at hc hF ⊢
  generalize env "f" = f, env "m" = m, env "d" = d, env "e" = e, env "r" = r, env "q" = q,
      env "a" = a, env "b" = b, env "c" = c, env "n" = n at *
  obtain ⟨⟨k1, rfl⟩, -, -, H1, H2, H3, H4, H5, H6, H7, H8, H9⟩ := hc
  obtain ⟨⟨H10, H11, H12⟩, H13, H14⟩ := hF
  have hn1 : P.pow x r * e + d ≠ 0 := fun h => (L.pow.ne_zero _ _ H12) (by linear_combination h)
  have hp1 := L.int_pow (v := d + e * P.pow x r) (e := (k1 : 𝕜)) (r := (P.pow x r
      * e + d) ^ k1) k1 (L.pow.ne_zero _ _ H12)
      (by ring) (by
      rw [show d + e * P.pow x r = (P.pow x r * e + d) by ring, ])
  simp only [hp1.2]
  refine ⟨⟨⟨H13, H14⟩, H10, H11, hp1.1⟩, ?_⟩
  ring

theorem rule27_v2fractional_real : CRule.HoldsFX rule27.heads rule27 .real :=
  ⟨by simp [Supported, rule27.heads], fun E _ => rule27_linear (Laws.realWith E)⟩

theorem rule27_v2fractional_complex : CRule.HoldsFX rule27.heads rule27 .complex :=
  ⟨by simp [Supported, rule27.heads], fun E _ => rule27_linear (Laws.complexWith E)⟩

theorem rule29_linear [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule29.conditions rule29.body rule29.result rule29.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule29, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, true_and, and_true,
    Bool.false_eq_true, false_and, false_or, Int.cast_zero] at hc hF ⊢
  generalize env "f" = f, env "m" = m, env "d" = d, env "e" = e, env "r" = r, env "q" = q,
      env "a" = a, env "b" = b, env "c" = c, env "n" = n, env "p" = p at *
  obtain ⟨⟨k1, rfl⟩, -, -, -, -, H1, H2, H3, H4, H5, H6, H7, H8, H9, H10⟩ := hc
  obtain ⟨⟨H11, H12, H13⟩, ⟨H14, H15⟩, H16⟩ := hF
  have hn1 : P.pow x r * e + d ≠ 0 := fun h => (L.pow.ne_zero _ _ H13) (by linear_combination h)
  have hp1 := L.int_pow (v := d + e * P.pow x r) (e := (k1 : 𝕜)) (r := (P.pow x r
      * e + d) ^ k1) k1 (L.pow.ne_zero _ _ H13)
      (by ring) (by
      rw [show d + e * P.pow x r = (P.pow x r * e + d) by ring, ])
  simp only [hp1.2]
  refine ⟨⟨⟨⟨H14, H15⟩, H16⟩, H11, H12, hp1.1⟩, ?_⟩
  ring

theorem rule29_v2fractional_real : CRule.HoldsFX rule29.heads rule29 .real :=
  ⟨by simp [Supported, rule29.heads], fun E _ => rule29_linear (Laws.realWith E)⟩

theorem rule29_v2fractional_complex : CRule.HoldsFX rule29.heads rule29 .complex :=
  ⟨by simp [Supported, rule29.heads], fun E _ => rule29_linear (Laws.complexWith E)⟩

end

end OSR.Rubi.S3_1_4
