module

public import OSR.Rubi.C6.S6_7_8.Stated
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.OffCutWeights
public import OSR.Toolkit.OffLogLaws

@[expose] public section
noncomputable section

/-! # Rubi section 6.7.8: proofs over ℂ off the branch cuts -/

namespace OSR.Rubi.S6_7_8

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule3_reduction [CharZero 𝕜] (L : Laws I P) (lc : LogCalc I) :
    AntiderivRecHoldsF I P "x" rule3.conditions rule3.body rule3.result rule3.integrals := by
  refine L.reduction (derivative% rule3) rfl (by decide) fun env hc x hF => ?_
  simp only [rule3, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq, ne_eq,
      not_false_eq_true, Function.update_of_ne, Function.update_self, true_and, and_true,
      Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg,
      zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_zero, IsEmpty.forall_iff,
      Smooth] at hc hF ⊢
  generalize env "d" = d, env "a" = a, env "b" = b, env "c" = c, env "n" = n at *
  have H1 := hc
  obtain ⟨⟨H2, H3⟩, H4⟩ := hF
  have hp1 := L.shift (v := x) (e := n + -1) (r := P.pow x n * x⁻¹) 1 (-1) H2 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp1.2]
  refine ⟨⟨⟨⟨⟨⟨H2, H3⟩, L.sinh_defined _⟩, H1⟩, ⟨⟨H2, H3⟩, L.cosh_defined _⟩, H1⟩,
      fun _ => FnDeriv.ln lc H3 rfl, fun _ => FnDeriv.ln lc H3 rfl⟩, ?_⟩
  have hx1 : P.pow x n ≠ 0 := (L.pow_ne H2)
  have hn1 : c ≠ 0 := fun h => (lc.ln_ne _ H3) (by linear_combination P.pow x n * h)
  have hx2 : x ≠ 0 := (L.pow.ne_zero _ _ H2)
  generalize P.pow x n = X1 at *
  generalize I.ln (c * X1) = X2 at *
  generalize I.fn .sinh (d * (a + b * X2)) = X3 at *
  generalize I.fn .cosh (d * (a + b * X2)) = X4 at *
  generalize eD1 : b ^ 2 * d ^ 2 * n ^ 2 + -1 * 1 = D1 at *
  field_simp
  subst eD1
  ring

/-- 6.7.8 #3 over `ℂ` where `c x^n` is not on the branch cut of the logarithm. -/
def rule3_off_cut : CRule := {rule3 with
  id := rule3.id ++ "_off_cut"
  conditions := rule3.conditions ++ [.ne (.var "c") (.int 0), .ne (.var "n") (.int 0)]
  offCutComplex := [.app2 .mul (.var "c") (.pow (.var "x") (.var "n"))]}

def rule3_off_cut.heads : List OSR.HeadSem := []

theorem rule3_off_cut_v2fractional_complex :
    CRule.HoldsFX rule3_off_cut.heads rule3_off_cut .complex :=
  holdsFX_offCut (by decide) (by simp [Supported, rule3_off_cut.heads])
    (fun _ _ => cutThin_mul_pow (by decide) (by decide) (by simp [rule3_off_cut])
      (by simp [rule3_off_cut]) (by decide) (by decide))
    fun E _ => AntiderivRecHoldsF.plain (rule3_reduction (Laws.offLog E) (LogCalc.offLog E))
      fun _ h =>
      List.mem_append_left _ h

theorem rule4_reduction [CharZero 𝕜] (L : Laws I P) (lc : LogCalc I) :
    AntiderivRecHoldsF I P "x" rule4.conditions rule4.body rule4.result rule4.integrals := by
  refine L.reduction (derivative% rule4) rfl (by decide) fun env hc x hF => ?_
  simp only [rule4, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq, ne_eq,
      not_false_eq_true, Function.update_of_ne, Function.update_self, true_and, and_true,
      Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg,
      zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_zero, IsEmpty.forall_iff,
      Smooth] at hc hF ⊢
  generalize env "d" = d, env "a" = a, env "b" = b, env "c" = c, env "n" = n at *
  have H1 := hc
  obtain ⟨⟨H2, H3⟩, H4⟩ := hF
  have hp1 := L.shift (v := x) (e := n + -1) (r := P.pow x n * x⁻¹) 1 (-1) H2 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp1.2]
  refine ⟨⟨⟨⟨⟨⟨H2, H3⟩, L.cosh_defined _⟩, H1⟩, ⟨⟨H2, H3⟩, L.sinh_defined _⟩, H1⟩,
      fun _ => FnDeriv.ln lc H3 rfl, fun _ => FnDeriv.ln lc H3 rfl⟩, ?_⟩
  have hx1 : P.pow x n ≠ 0 := (L.pow_ne H2)
  have hn1 : c ≠ 0 := fun h => (lc.ln_ne _ H3) (by linear_combination P.pow x n * h)
  have hx2 : x ≠ 0 := (L.pow.ne_zero _ _ H2)
  generalize P.pow x n = X1 at *
  generalize I.ln (c * X1) = X2 at *
  generalize I.fn .cosh (d * (a + b * X2)) = X3 at *
  generalize I.fn .sinh (d * (a + b * X2)) = X4 at *
  generalize eD1 : b ^ 2 * d ^ 2 * n ^ 2 + -1 * 1 = D1 at *
  field_simp
  subst eD1
  ring

/-- 6.7.8 #4 over `ℂ` where `c x^n` is not on the branch cut of the logarithm. -/
def rule4_off_cut : CRule := {rule4 with
  id := rule4.id ++ "_off_cut"
  conditions := rule4.conditions ++ [.ne (.var "c") (.int 0), .ne (.var "n") (.int 0)]
  offCutComplex := [.app2 .mul (.var "c") (.pow (.var "x") (.var "n"))]}

def rule4_off_cut.heads : List OSR.HeadSem := []

theorem rule4_off_cut_v2fractional_complex :
    CRule.HoldsFX rule4_off_cut.heads rule4_off_cut .complex :=
  holdsFX_offCut (by decide) (by simp [Supported, rule4_off_cut.heads])
    (fun _ _ => cutThin_mul_pow (by decide) (by decide) (by simp [rule4_off_cut])
      (by simp [rule4_off_cut]) (by decide) (by decide))
    fun E _ => AntiderivRecHoldsF.plain (rule4_reduction (Laws.offLog E) (LogCalc.offLog E))
      fun _ h =>
      List.mem_append_left _ h

end OSR.Rubi.S6_7_8
