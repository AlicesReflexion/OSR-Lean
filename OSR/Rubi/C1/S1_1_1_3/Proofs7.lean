module

public import OSR.Toolkit.LinearCombination
public import OSR.Calculus
public import OSR.Expr
public import OSR.Registry
public import OSR.Rubi.C1.S1_1_1_3.Stated2
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.PolyLog
public import OSR.Toolkit.RootSubstitution

@[expose] public section
noncomputable section

/-! # Rubi section 1.1.1.3: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S1_1_1_3

/-! Rules whose substitution is `y = u ^ (1/k)`, `k` the denominator of an exponent. -/

section

open OSR OSR.Calculus OSR.FractionalPower

theorem rule71_substF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (K : PowerCalc I P)
    (A : PowerAlg I P) (L : PowerRoot P) (D : ReadsDenominator I) :
    AntiderivSubstHoldsF I P rule71.x rule71.conditions rule71.body rule71.result
      rule71.integrals rule71.substs :=
  antiderivSubstHoldsF_root K A D (.inr (.inl ⟨"b", by decide, by decide, fun _ hc => ne_zero_of_ne
  (hc _ (List.mem_of_getElem? (i := 3) rfl)), rfl, rfl⟩)) (by decide) (fun _ hc => (hc _
  (List.mem_of_getElem? (i := 0) rfl)).2)
    fun env hc q v y w r => .mul_right (.mul_right (.root_pow K r) (.pow (.root_scaled K r
    (ne_zero_of_ne (hc _ (List.mem_of_getElem? (i := 3) rfl)))) (.var rfl) (by decide))) (.pow
    (.root_scaled K r (ne_zero_of_ne (hc _ (List.mem_of_getElem? (i := 3) rfl)))) (.var rfl) (by
    decide))

theorem rule71_v2fractional_real : CRule.HoldsFX rule71.heads rule71 .real :=
  ⟨by simp [Supported, rule71.heads, Heads.denominator], fun E hE => rule71_substF (PowerCalc.realWith E)
    (Toolkit.PowerAlg.realWith E) (PowerRoot.realWith E)
    (hE Heads.denominator (by simp [rule71.heads]) _ rfl)⟩

theorem rule71_v2fractional_complex : CRule.HoldsFX rule71.heads rule71 .complex :=
  ⟨by simp [Supported, rule71.heads, Heads.denominator], fun E hE => rule71_substF (PowerCalc.complexWith E)
    (Toolkit.PowerAlg.complexWith E) (PowerRoot.complexWith E)
    (hE Heads.denominator (by simp [rule71.heads]) _ rfl)⟩

theorem rule72_substF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (K : PowerCalc I P)
    (A : PowerAlg I P) (L : PowerRoot P) (D : ReadsDenominator I) :
    AntiderivSubstHoldsF I P rule72.x rule72.conditions rule72.body rule72.result
      rule72.integrals rule72.substs :=
  antiderivSubstHoldsF_root K A D (.inr (.inr ⟨"a", "b", by decide, by decide, by decide, fun _ hc
  => ne_zero_of_ne (hc _ (List.mem_of_getElem? (i := 5) rfl)), rfl, rfl⟩)) (by decide) (fun _ hc =>
  (hc _ (List.mem_of_getElem? (i := 0) rfl)).2)
    fun env hc q v y w r => .mul_right (.mul_right (.root_pow K r) (.pow (.root_linear K r
    (ne_zero_of_ne (hc _ (List.mem_of_getElem? (i := 5) rfl)))) (.var rfl) (by decide))) (.pow
    (.root_linear K r (ne_zero_of_ne (hc _ (List.mem_of_getElem? (i := 5) rfl)))) (.var rfl) (by
    decide))

theorem rule72_v2fractional_real : CRule.HoldsFX rule72.heads rule72 .real :=
  ⟨by simp [Supported, rule72.heads, Heads.denominator], fun E hE => rule72_substF (PowerCalc.realWith E)
    (Toolkit.PowerAlg.realWith E) (PowerRoot.realWith E)
    (hE Heads.denominator (by simp [rule72.heads]) _ rfl)⟩

theorem rule72_v2fractional_complex : CRule.HoldsFX rule72.heads rule72 .complex :=
  ⟨by simp [Supported, rule72.heads, Heads.denominator], fun E hE => rule72_substF (PowerCalc.complexWith E)
    (Toolkit.PowerAlg.complexWith E) (PowerRoot.complexWith E)
    (hE Heads.denominator (by simp [rule72.heads]) _ rfl)⟩

theorem listRule73_substF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (K : PowerCalc I P)
    (A : PowerAlg I P) (L : PowerRoot P) (D : ReadsDenominator I) :
    AntiderivSubstHoldsF I P listRule73.x listRule73.conditions listRule73.body listRule73.result
      listRule73.integrals listRule73.substs :=
  antiderivSubstHoldsF_root K A D (.inr (.inl ⟨"e", by decide, by decide, fun _ hc => ne_zero_of_ne
  (hc _ (List.mem_of_getElem? (i := 4) rfl)), rfl, rfl⟩)) (by decide) (fun _ hc => (hc _
  (List.mem_of_getElem? (i := 1) rfl)).2)
    fun env hc q v y w r => .mul_right (.mul_right (.root_pow K r) (.pow (.root_scaled K r
    (ne_zero_of_ne (hc _ (List.mem_of_getElem? (i := 4) rfl)))) (.var rfl) (by decide))) (.pow
    (.root_scaled K r (ne_zero_of_ne (hc _ (List.mem_of_getElem? (i := 4) rfl)))) (.var rfl) (by
    decide))

theorem listRule73_v2fractional_real : CRule.HoldsFX listRule73.heads listRule73 .real :=
  ⟨by simp [Supported, listRule73.heads, Heads.denominator], fun E hE => listRule73_substF (PowerCalc.realWith E)
    (Toolkit.PowerAlg.realWith E) (PowerRoot.realWith E)
    (hE Heads.denominator (by simp [listRule73.heads]) _ rfl)⟩

theorem listRule73_v2fractional_complex : CRule.HoldsFX listRule73.heads listRule73 .complex :=
  ⟨by simp [Supported, listRule73.heads, Heads.denominator], fun E hE => listRule73_substF (PowerCalc.complexWith E)
    (Toolkit.PowerAlg.complexWith E) (PowerRoot.complexWith E)
    (hE Heads.denominator (by simp [listRule73.heads]) _ rfl)⟩

end

end OSR.Rubi.S1_1_1_3

/-! ### Results that are linear combinations of integrals -/

namespace OSR.Rubi.S1_1_1_3

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule11_linear [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule11.conditions rule11.body rule11.result rule11.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule11, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "m" = m, env "c" = c, env "d" = d, env "n" = n,
      env "f" = f, env "p" = p at *
  obtain ⟨hq1, hq2, -, -, H1, H2, H3, H4, H5, H6⟩ := hc
  obtain rfl : a = -(b * c) / d := (eq_div_iff (H4)).2 (by linear_combination hq1)
  obtain rfl : m = n + 1 := by linear_combination hq2
  obtain ⟨⟨H7, H8⟩, H9⟩ := hF
  have hp1 := L.shift (v := -(b * c) / d + b * x) (e := n) (r := P.pow (-(b * c) / d + b
      * x) (n + 1) * (-(b * c) / d + b * x)⁻¹) 1 (-1) H7 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp2 := L.shift (v := f * x) (e := p + 1) (r := P.pow (f * x) p * (f * x)) 1 1 H9 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2]
  refine ⟨⟨⟨⟨hp1.1, H8⟩, H9⟩, ⟨hp1.1, H8⟩, hp2.1⟩, H6, ?_⟩
  have hx1 : -(b * c) / d + b * x ≠ 0 := (L.pow.ne_zero _ _ H7)
  generalize P.pow (c + d * x) n = X1 at *
  generalize P.pow (f * x) p = X2 at *
  generalize P.pow (-(b * c) / d + b * x) (n + 1) = X3 at *
  generalize eD1 : -(b * c) / d + b * x = D1 at *
  field_simp
  subst eD1
  field_simp

theorem rule11_v2fractional_real : CRule.HoldsFX rule11.heads rule11 .real :=
  ⟨by simp [Supported, rule11.heads], fun E _ => rule11_linear (Laws.realWith E)⟩

theorem rule11_v2fractional_complex : CRule.HoldsFX rule11.heads rule11 .complex :=
  ⟨by simp [Supported, rule11.heads], fun E _ => rule11_linear (Laws.complexWith E)⟩

theorem listRule10_linear [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" listRule10.conditions listRule10.body listRule10.result listRule10.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [listRule10, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq,
    ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false,
    true_and, and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "m" = m, env "c" = c, env "d" = d, env "n" = n,
      env "f" = f, env "p" = p at *
  obtain ⟨hq1, hq2, -, -, H1, H2, H3, H4, H5, H6⟩ := hc
  obtain rfl : a = -(b * c) / d := (eq_div_iff (H4)).2 (by linear_combination hq1)
  obtain rfl : m = n + 1 := by linear_combination hq2
  obtain ⟨⟨H7, H8⟩, H9⟩ := hF
  have hp1 := L.shift (v := -(b * c) / d + b * x) (e := n) (r := P.pow (-(b * c) / d + b
      * x) (n + 1) * (-(b * c) / d + b * x)⁻¹) 1 (-1) H7 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp2 := L.shift (v := f * x) (e := p + 1) (r := P.pow (f * x) p * (f * x)) 1 1 H9 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2]
  refine ⟨⟨⟨⟨hp1.1, H8⟩, H9⟩, ⟨hp1.1, H8⟩, hp2.1⟩, H6, ?_⟩
  have hx1 : -(b * c) / d + b * x ≠ 0 := (L.pow.ne_zero _ _ H7)
  generalize P.pow (c + d * x) n = X1 at *
  generalize P.pow (f * x) p = X2 at *
  generalize P.pow (-(b * c) / d + b * x) (n + 1) = X3 at *
  generalize eD1 : -(b * c) / d + b * x = D1 at *
  field_simp
  subst eD1
  field_simp

theorem listRule10_v2fractional_real : CRule.HoldsFX listRule10.heads listRule10 .real :=
  ⟨by simp [Supported, listRule10.heads], fun E _ => listRule10_linear (Laws.realWith E)⟩

theorem listRule10_v2fractional_complex : CRule.HoldsFX listRule10.heads listRule10 .complex :=
  ⟨by simp [Supported, listRule10.heads], fun E _ => listRule10_linear (Laws.complexWith E)⟩

end

end OSR.Rubi.S1_1_1_3
