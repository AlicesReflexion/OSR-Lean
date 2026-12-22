module

public import OSR.Toolkit.LinearCombination
public import OSR.Calculus
public import OSR.Expr
public import OSR.Registry
public import OSR.Rubi.C1.S1_1_2_4.Stated2
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.SubstitutionRule
public import OSR.Toolkit.PolyLog
public import OSR.Toolkit.RootSubstitution

@[expose] public section
noncomputable section

/-! # Rubi section 1.1.2.4: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S1_1_2_4

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Rubi.Stated.Common Filter Topology

theorem rule30_v2fractional_real : CRule.HoldsFX rule30.heads rule30 .real :=
  ⟨by simp [Supported, rule30.heads], fun _ _ => antiderivRecHoldsF_self (by decide)⟩

theorem rule30_v2fractional_complex : CRule.HoldsFX rule30.heads rule30 .complex :=
  ⟨by simp [Supported, rule30.heads], fun _ _ => antiderivRecHoldsF_self (by decide)⟩

end

/-! Rules whose substitution is `y = u ^ (1/k)`, `k` the denominator of an exponent. -/

section

open OSR OSR.Calculus OSR.FractionalPower

theorem rule34_substF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (K : PowerCalc I P)
    (A : PowerAlg I P) (L : PowerRoot P) (D : ReadsDenominator I) :
    AntiderivSubstHoldsF I P rule34.x rule34.conditions rule34.body rule34.result
      rule34.integrals rule34.substs :=
  antiderivSubstHoldsF_root K A D (.inr (.inl ⟨"e", by decide, by decide, fun _ hc => ne_zero_of_ne
  (hc _ (List.mem_of_getElem? (i := 4) rfl)), rfl, rfl⟩)) (by decide) (fun _ hc => (hc _
  (List.mem_of_getElem? (i := 1) rfl)).2)
    fun env hc q v y w r => .mul_right (.mul_right (.root_pow K r) (.pow (.app2 _ (.var rfl)
    (.root_lit K r (ne_zero_of_ne (hc _ (List.mem_of_getElem? (i := 4) rfl))))) (.var rfl) (by
    decide))) (.pow (.app2 _ (.var rfl) (.root_lit K r (ne_zero_of_ne (hc _ (List.mem_of_getElem?
    (i := 4) rfl))))) (.var rfl) (by decide))

theorem rule34_v2fractional_real : CRule.HoldsFX rule34.heads rule34 .real :=
  ⟨by simp [Supported, rule34.heads, Heads.denominator], fun E hE => rule34_substF (PowerCalc.realWith E)
    (Toolkit.PowerAlg.realWith E) (PowerRoot.realWith E)
    (hE Heads.denominator (by simp [rule34.heads]) _ rfl)⟩

theorem rule34_v2fractional_complex : CRule.HoldsFX rule34.heads rule34 .complex :=
  ⟨by simp [Supported, rule34.heads, Heads.denominator], fun E hE => rule34_substF (PowerCalc.complexWith E)
    (Toolkit.PowerAlg.complexWith E) (PowerRoot.complexWith E)
    (hE Heads.denominator (by simp [rule34.heads]) _ rfl)⟩

end

end OSR.Rubi.S1_1_2_4

/-! ### Results that are linear combinations of integrals -/

namespace OSR.Rubi.S1_1_2_4

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule51_linear [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule51.conditions rule51.body rule51.result rule51.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule51, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsEmpty.forall_iff] at hc hF ⊢
  generalize env "e" = e, env "m" = m, env "c" = c, env "d" = d, env "q" = q, env "a" = a,
      env "b" = b at *
  obtain ⟨H1, -, -, H2, H3, H4, H5, H6, H7, H8⟩ := hc
  obtain ⟨⟨H9, H10⟩, H11⟩ := hF
  have hp1 := L.shift (v := e * x) (e := m + -1 * 2) (r := P.pow (e * x) m * ((e
      * x) ^ 2)⁻¹) 1 (-2) H9 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp1.2]
  refine ⟨⟨⟨hp1.1, H10⟩, ⟨hp1.1, H10⟩, H11⟩, ⟨H8, H8⟩, ?_⟩
  have hn1 : x ≠ 0 := fun h => (L.pow.ne_zero _ _ H9) (by linear_combination e * h)
  generalize P.pow (e * x) m = X1 at *
  generalize P.pow (c + d * x ^ 2) q = X2 at *
  generalize eD1 : a + b * x ^ 2 = D1 at *
  field_simp
  subst eD1
  ring

theorem rule51_v2fractional_real : CRule.HoldsFX rule51.heads rule51 .real :=
  ⟨by simp [Supported, rule51.heads], fun E _ => rule51_linear (Laws.realWith E)⟩

theorem rule51_v2fractional_complex : CRule.HoldsFX rule51.heads rule51 .complex :=
  ⟨by simp [Supported, rule51.heads], fun E _ => rule51_linear (Laws.complexWith E)⟩

theorem rule52_linear [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule52.conditions rule52.body rule52.result rule52.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule52, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_zero,
    IsEmpty.forall_iff] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "p" = p, env "c" = c, env "d" = d at *
  obtain ⟨H1, Hg1, H2, H3, H4, H5⟩ := hc
  obtain ⟨H6, H7⟩ := hF
  have hp1 := L.shift (v := a + b * x ^ 2) (e := p + -1 * 1) (r := P.pow (a + b * x ^ 2) p
      * (a + b * x ^ 2)⁻¹) 1 (-1) H6 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp1.2]
  refine ⟨⟨hp1.1, hp1.1, H7⟩, ⟨H5, H5⟩, ?_⟩
  have hx1 : a + b * x ^ 2 ≠ 0 := (L.pow.ne_zero _ _ H6)
  generalize P.pow (a + b * x ^ 2) p = X1 at *
  generalize eD1 : a + b * x ^ 2 = D1 at *
  generalize eD2 : c + d * x ^ 2 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rule52_v2fractional_real : CRule.HoldsFX rule52.heads rule52 .real :=
  ⟨by simp [Supported, rule52.heads], fun E _ => rule52_linear (Laws.realWith E)⟩

theorem rule52_v2fractional_complex : CRule.HoldsFX rule52.heads rule52 .complex :=
  ⟨by simp [Supported, rule52.heads], fun E _ => rule52_linear (Laws.complexWith E)⟩

end

end OSR.Rubi.S1_1_2_4
