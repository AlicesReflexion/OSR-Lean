module

public import OSR.Toolkit.LinearCombination
public import OSR.Calculus
public import OSR.Expr
public import OSR.Registry
public import OSR.Rubi.C3.S3_2_3.Stated3
public import OSR.Toolkit.MathlibImports

@[expose] public section
noncomputable section

/-! # Rubi section 3.2.3: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S3_2_3

end OSR.Rubi.S3_2_3

/-! ### Results that are linear combinations of integrals -/

namespace OSR.Rubi.S3_2_3

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule19_linear [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule19.conditions rule19.body rule19.result rule19.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule19, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, true_and, and_true, Bool.false_eq_true, false_and, false_or,
    Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_zero] at hc hF ⊢
  generalize env "e" = e, env "f" = f, env "a" = a, env "b" = b, env "p" = p, env "c" = c,
      env "d" = d, env "q" = q, env "r" = r, env "s" = s at *
  obtain ⟨⟨k1, rfl⟩, Hg1, -, -, H1, H2, H3, H4, H5, H6, H7⟩ := hc
  obtain ⟨⟨H8, H9, H10⟩, ⟨⟨⟨H11, H12⟩, H13⟩, H14⟩, H15⟩ := hF
  have hp1 := L.int_pow (v := I.ln (e * P.pow (f * P.pow (a + b * x) p * P.pow (c + d
      * x) q) r)) (e := (k1 : 𝕜)) (r := I.ln (e * P.pow (f * P.pow (a + b * x) p * P.pow (c + d
      * x) q) r) ^ k1) k1 (L.pow.ne_zero _ _ H15)
      (by ring) (rfl)
  simp only [hp1.2]
  refine ⟨⟨⟨⟨⟨⟨H11, H12⟩, H13⟩, H14⟩, hp1.1⟩, H8, H9, H10⟩, ?_⟩
  ring

theorem rule19_v2fractional_real : CRule.HoldsFX rule19.heads rule19 .real :=
  ⟨by simp [Supported, rule19.heads, Heads.polyQ], fun E _ => rule19_linear (Laws.realWith E)⟩

theorem rule19_v2fractional_complex : CRule.HoldsFX rule19.heads rule19 .complex :=
  ⟨by simp [Supported, rule19.heads, Heads.polyQ], fun E _ => rule19_linear (Laws.complexWith E)⟩

theorem rule20_linear [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule20.conditions rule20.body rule20.result rule20.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule20, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, true_and, and_true, Bool.false_eq_true, false_and, false_or,
    Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_zero] at hc hF ⊢
  generalize env "e" = e, env "f" = f, env "a" = a, env "b" = b, env "p" = p, env "c" = c,
      env "d" = d, env "q" = q, env "r" = r, env "s" = s at *
  obtain ⟨-, -, H1, H2, H3, H4, H5, H6, H7, H8⟩ := hc
  obtain ⟨⟨H9, H10, H11⟩, ⟨⟨⟨H12, H13⟩, H14⟩, H15⟩, H16⟩ := hF
  exact ⟨⟨H9, H10, H11⟩, ⟨⟨⟨H12, H13⟩, H14⟩, H15⟩, H16⟩

theorem rule20_v2fractional_real : CRule.HoldsFX rule20.heads rule20 .real :=
  ⟨by simp [Supported, rule20.heads, Heads.polyQ], fun E _ => rule20_linear (Laws.realWith E)⟩

theorem rule20_v2fractional_complex : CRule.HoldsFX rule20.heads rule20 .complex :=
  ⟨by simp [Supported, rule20.heads, Heads.polyQ], fun E _ => rule20_linear (Laws.complexWith E)⟩

theorem rule22_linear [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule22.conditions rule22.body rule22.result rule22.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule22, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, true_and, and_true, Bool.false_eq_true, false_and, false_or,
    Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_zero] at hc hF ⊢
  generalize env "e" = e, env "f" = f, env "g" = g, env "w0" = w0, env "w1" = w1, env "r" = r,
      env "s" = s at *
  obtain ⟨H1, H2, H3, H4, H5, H6⟩ := hc
  obtain ⟨H7, ⟨⟨⟨H8, H9⟩, H10⟩, H11⟩, H12⟩ := hF
  have hp1 := L.shift (v := f * (I.ext.fn "v" [x] + g * (w0 + w1 * x)) * (w0 + w1
      * x)⁻¹) (e := r) (r := P.pow (f * (g + I.ext.fn "v" [x] * (w0 + w1
      * x)⁻¹)) r) 1 0 H10 (by (generalize I.ext.fn "v" [x] = X1 at *; field_simp; ring))
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  simp only [hp1.2, and_true]
  exact ⟨H7, ⟨⟨⟨H8, H9⟩, hp1.1⟩, H11⟩, H12⟩

theorem rule22_v2fractional_real : CRule.HoldsFX rule22.heads rule22 .real :=
  ⟨by simp [Supported, rule22.heads], fun E _ => rule22_linear (Laws.realWith E)⟩

theorem rule22_v2fractional_complex : CRule.HoldsFX rule22.heads rule22 .complex :=
  ⟨by simp [Supported, rule22.heads], fun E _ => rule22_linear (Laws.complexWith E)⟩

end

end OSR.Rubi.S3_2_3
