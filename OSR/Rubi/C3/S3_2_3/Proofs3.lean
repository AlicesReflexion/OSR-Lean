module

public import OSR.Calculus
public import OSR.Expr
public import OSR.Registry
public import OSR.Rubi.C3.S3_2_3.Stated3
public import OSR.Toolkit.LinearCombination
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.PolyLog
public import OSR.Toolkit.ReductionFormula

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

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule13_reduction [CharZero 𝕜] (L : Laws I P) (lc : LogCalc I) :
    AntiderivRecHoldsF I P "x" rule13.conditions rule13.body rule13.result rule13.integrals := by
  refine L.reduction (derivative% rule13) rfl (by decide) fun env hc x hF => ?_
  simp only [rule13, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_zero,
    Smooth] at hc hF ⊢
  generalize env "k" = k, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "i" = i,
      env "j" = j, env "g" = g, env "h" = h₀, env "t" = t, env "u" = u, env "e" = e, env "f" = f,
      env "p" = p, env "q" = q, env "r" = r, env "s" = s at *
  obtain ⟨H1, hq1, H2, H3, H4, H5, H6, H7, H8, H9, H10, H11, H12, H13, H14, H15, H16⟩ := hc
  obtain rfl : p = -q := by linear_combination hq1
  obtain ⟨⟨H17, ⟨H18, H19⟩, H20⟩, ⟨⟨⟨H21, H22⟩, H23⟩, H24⟩, H25⟩ := hF
  have hp1 := L.shift (v := g + h₀ * x) (e := t + -1) (r := P.pow (g + h₀ * x) t * (g + h₀
      * x)⁻¹) 1 (-1) H18 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp2 := L.shift (v := a + b * x) (e := (-q) + -1) (r := P.pow (a + b * x) (-q) * (a + b
      * x)⁻¹) 1 (-1) H21 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp3 := L.shift (v := c + d * x) (e := q + -1) (r := P.pow (c + d * x) q * (c + d
      * x)⁻¹) 1 (-1) H22 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2, hp3.2]
  have hp4 := L.shift (v := j * P.pow (g + h₀ * x) t) (e := u + -1) (r := P.pow (j
      * P.pow (g + h₀ * x) t) u * (j * P.pow (g + h₀ * x) t)⁻¹) 1 (-1) H19 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp5 := L.shift (v := f * P.pow (a + b * x) (-q) * P.pow (c + d
      * x) q) (e := r + -1) (r := P.pow (f * P.pow (a + b * x) (-q) * P.pow (c + d * x) q) r * (f
      * P.pow (a + b * x) (-q) * P.pow (c + d * x) q)⁻¹) 1 (-1) H23 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp4.2, hp5.2]
  have hp6 := L.shift (v := I.ln (e * P.pow (f * P.pow (a + b * x) (-q) * P.pow (c + d
      * x) q) r)) (e := s + 1) (r := P.pow (I.ln (e * P.pow (f * P.pow (a + b * x) (-q)
      * P.pow (c + d * x) q) r)) s * I.ln (e * P.pow (f * P.pow (a + b * x) (-q) * P.pow (c + d
      * x) q) r)) 1 1 H25 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp7 := L.shift (v := I.ln (e * P.pow (f * P.pow (a + b * x) (-q) * P.pow (c + d
      * x) q) r)) (e := s + 1 + -1) (r := P.pow (I.ln (e * P.pow (f * P.pow (a + b * x) (-q)
      * P.pow (c + d * x) q) r)) s) 1 0 H25 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  simp only [hp6.2, hp7.2]
  have hn1 : a * d - b * c ≠ 0 := fun h => H1 (by linear_combination -1 * h)
  have hn2 : s + 1 ≠ 0 := fun h => (sub_ne_zero.2 H2) (by linear_combination h)
  have hn3 : (-q) * r * (s + 1) * (b * c + -1 * a * d) ≠ 0 := by
    rw [show (-q) * r * (s + 1) * (b * c + -1 * a * d) = (a * d - b * c) * q * r * (s + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (hn1) (H14)) (H15)) (hn2)
  refine ⟨⟨⟨⟨⟨⟨H21, H22⟩, H23⟩, H24⟩, hp6.1⟩, (L.pow.ne_zero _ _ H18)⟩, ⟨⟨⟨⟨⟨⟨H18, H19⟩, H20⟩,
      ⟨⟨⟨H21, H22⟩, H23⟩, H24⟩, hp6.1⟩, hn3⟩, hn3⟩, fun _ => FnDeriv.ln lc H20 rfl,
      fun _ => FnDeriv.ln lc H24 rfl⟩, ?_⟩
  have hx1 : P.pow (f * P.pow (a + b * x) (-q) * P.pow (c + d * x) q) r ≠ 0 := (L.pow_ne H23)
  have hx2 : P.pow (j * P.pow (g + h₀ * x) t) u ≠ 0 := (L.pow_ne H19)
  have hx3 : P.pow (a + b * x) (-q) ≠ 0 := (L.pow_ne H21)
  have hx4 : P.pow (c + d * x) q ≠ 0 := (L.pow_ne H22)
  have hx5 : P.pow (g + h₀ * x) t ≠ 0 := (L.pow_ne H18)
  have hx6 : g + h₀ * x ≠ 0 := (L.pow.ne_zero _ _ H18)
  have hx7 : a + b * x ≠ 0 := (L.pow.ne_zero _ _ H21)
  have hx8 : c + d * x ≠ 0 := (L.pow.ne_zero _ _ H22)
  have hn4 : s + 1 ≠ 0 := fun h => hn2 (by linear_combination h)
  generalize P.pow (g + h₀ * x) t = X1 at *
  generalize P.pow (a + b * x) (-q) = X2 at *
  generalize P.pow (c + d * x) q = X3 at *
  generalize P.pow (j * X1) u = X4 at *
  generalize P.pow (f * X2 * X3) r = X5 at *
  generalize I.ln (e * X5) = X6 at *
  generalize P.pow X6 s = X7 at *
  generalize I.ln (i * X4) = X8 at *
  generalize eD1 : g + h₀ * x = D1 at *
  generalize eD2 : a + b * x = D2 at *
  generalize eD3 : c + d * x = D3 at *
  generalize eD4 : s + 1 = D4 at *
  generalize eD5 : b * c + -1 * a * d = D5 at *
  field_simp
  subst eD1 eD2 eD3 eD4 eD5
  ring

theorem rule13_v2fractional_real : CRule.HoldsFX rule13.heads rule13 .real :=
  ⟨by simp [Supported, rule13.heads], fun E _ =>
    rule13_reduction (Laws.realWith E) (LogCalc.realWith E)⟩

end

end OSR.Rubi.S3_2_3
