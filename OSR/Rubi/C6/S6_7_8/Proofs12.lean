module

public import OSR.Rubi.C6.S6_7_8.Stated
public import OSR.Rubi.C6.S6_7_8.Proofs8
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.OffCutWeights
public import OSR.Toolkit.OffLogLaws

@[expose] public section
noncomputable section

/-! # Rubi section 6.7.8: `(e x)^m` times `sinh` or `cosh` of a logarithm, over ℝ and over ℂ off its cut -/

namespace OSR.Rubi.S6_7_8

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule15_reduction [CharZero 𝕜] (L : Laws I P) (lc : LogCalc I) :
    AntiderivRecHoldsF I P "x" rule15.conditions rule15.body rule15.result [] := by
  refine L.reduction (derivative% rule15) rfl (by decide) fun env hc x hF => ?_
  simp only [rule15, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq, ne_eq,
      not_false_eq_true, Function.update_of_ne, Function.update_self, true_and, and_true,
      Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg,
      zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_zero, IsEmpty.forall_iff, Bool.false_and,
      Smooth] at hc hF ⊢
  generalize env "d" = d, env "a" = a, env "b" = b, env "c" = c, env "n" = n, env "e" = e, env "m" = m at *
  obtain ⟨H1, H0, H2, H3⟩ := hc
  obtain ⟨H8, ⟨H4, H5⟩, -⟩ := hF
  have hp1 := L.shift (v := x) (e := n + -1) (r := P.pow x n * x⁻¹) 1 (-1) H4 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp6 := L.shift (v := e * x) (e := m + 1) (r := P.pow (e * x) m * (e * x)) 1 1 H8 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp7 := L.shift (v := e * x) (e := m + 1 + -1) (r := P.pow (e * x) m) 1 0 H8 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  simp only [hp1.2, hp6.2, hp7.2]
  have hD2 : b ^ 2 * d ^ 2 * e * n ^ 2 + -1 * e * (m + 1) ^ 2 ≠ 0 := by
    rw [show b ^ 2 * d ^ 2 * e * n ^ 2 + -1 * e * (m + 1) ^ 2 =
      e * (b ^ 2 * d ^ 2 * n ^ 2 + -1 * (m + 1) ^ 2) by ring]
    exact mul_ne_zero H0 H1
  refine ⟨⟨⟨⟨⟨hp6.1, ⟨H4, H5⟩, L.sinh_defined _⟩, hD2⟩, ⟨hp6.1, ⟨H4, H5⟩, L.cosh_defined _⟩, hD2⟩,
    fun _ => FnDeriv.ln lc H5 rfl, fun _ => FnDeriv.ln lc H5 rfl⟩, ?_⟩
  have hx1 := L.pow_ne H4
  have hx2 := L.pow.ne_zero _ _ H4
  generalize I.fn .sinh (d * (a + b * I.ln (c * P.pow x n))) = S at *
  generalize I.fn .cosh (d * (a + b * I.ln (c * P.pow x n))) = C at *
  generalize P.pow x n = X at *
  generalize P.pow (e * x) m = Y at *
  generalize eD1 : b ^ 2 * d ^ 2 * n ^ 2 + -1 * (m + 1) ^ 2 = D1 at *
  rw [show b ^ 2 * d ^ 2 * e * n ^ 2 + -1 * e * (m + 1) ^ 2 = e * D1 by rw [← eD1]; ring]
  field_simp
  subst eD1
  ring

theorem rule15_v2fractional_real : CRule.HoldsFX rule15.heads rule15 .real :=
  ⟨by simp [Supported, rule15.heads], fun E _ =>
    AntiderivRecHoldsF.plain (rule15_reduction (Laws.realWith E) (LogCalc.realWith E)) fun _ h => h⟩

theorem rule15_v2fractional_complex : CRule.HoldsFX rule15.heads rule15 .complex :=
  holdsFX_offCut (by decide) (by simp [Supported, rule15.heads])
    (fun _ _ => cutThin_mul_pow (by decide) (by decide) (by simp [rule15]) (by simp [rule15]) (by decide) (by decide))
    fun E _ => AntiderivRecHoldsF.plain (rule15_reduction (Laws.offLog E) (LogCalc.offLog E)) fun _ h => h

theorem rule16_reduction [CharZero 𝕜] (L : Laws I P) (lc : LogCalc I) :
    AntiderivRecHoldsF I P "x" rule16.conditions rule16.body rule16.result [] := by
  refine L.reduction (derivative% rule16) rfl (by decide) fun env hc x hF => ?_
  simp only [rule16, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq, ne_eq,
      not_false_eq_true, Function.update_of_ne, Function.update_self, true_and, and_true,
      Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg,
      zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_zero, IsEmpty.forall_iff, Bool.false_and,
      Smooth] at hc hF ⊢
  generalize env "d" = d, env "a" = a, env "b" = b, env "c" = c, env "n" = n, env "e" = e, env "m" = m at *
  obtain ⟨H1, H0, H2, H3⟩ := hc
  obtain ⟨H8, ⟨H4, H5⟩, -⟩ := hF
  have hp1 := L.shift (v := x) (e := n + -1) (r := P.pow x n * x⁻¹) 1 (-1) H4 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp6 := L.shift (v := e * x) (e := m + 1) (r := P.pow (e * x) m * (e * x)) 1 1 H8 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp7 := L.shift (v := e * x) (e := m + 1 + -1) (r := P.pow (e * x) m) 1 0 H8 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  simp only [hp1.2, hp6.2, hp7.2]
  have hD2 : b ^ 2 * d ^ 2 * e * n ^ 2 + -1 * e * (m + 1) ^ 2 ≠ 0 := by
    rw [show b ^ 2 * d ^ 2 * e * n ^ 2 + -1 * e * (m + 1) ^ 2 =
      e * (b ^ 2 * d ^ 2 * n ^ 2 + -1 * (m + 1) ^ 2) by ring]
    exact mul_ne_zero H0 H1
  refine ⟨⟨⟨⟨⟨hp6.1, ⟨H4, H5⟩, L.cosh_defined _⟩, hD2⟩, ⟨hp6.1, ⟨H4, H5⟩, L.sinh_defined _⟩, hD2⟩,
    fun _ => FnDeriv.ln lc H5 rfl, fun _ => FnDeriv.ln lc H5 rfl⟩, ?_⟩
  have hx1 := L.pow_ne H4
  have hx2 := L.pow.ne_zero _ _ H4
  generalize I.fn .sinh (d * (a + b * I.ln (c * P.pow x n))) = S at *
  generalize I.fn .cosh (d * (a + b * I.ln (c * P.pow x n))) = C at *
  generalize P.pow x n = X at *
  generalize P.pow (e * x) m = Y at *
  generalize eD1 : b ^ 2 * d ^ 2 * n ^ 2 + -1 * (m + 1) ^ 2 = D1 at *
  rw [show b ^ 2 * d ^ 2 * e * n ^ 2 + -1 * e * (m + 1) ^ 2 = e * D1 by rw [← eD1]; ring]
  field_simp
  subst eD1
  ring

theorem rule16_v2fractional_real : CRule.HoldsFX rule16.heads rule16 .real :=
  ⟨by simp [Supported, rule16.heads], fun E _ =>
    AntiderivRecHoldsF.plain (rule16_reduction (Laws.realWith E) (LogCalc.realWith E)) fun _ h => h⟩

theorem rule16_v2fractional_complex : CRule.HoldsFX rule16.heads rule16 .complex :=
  holdsFX_offCut (by decide) (by simp [Supported, rule16.heads])
    (fun _ _ => cutThin_mul_pow (by decide) (by decide) (by simp [rule16]) (by simp [rule16]) (by decide) (by decide))
    fun E _ => AntiderivRecHoldsF.plain (rule16_reduction (Laws.offLog E) (LogCalc.offLog E)) fun _ h => h

end

end OSR.Rubi.S6_7_8
