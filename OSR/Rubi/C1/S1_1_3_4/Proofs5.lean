module

public import OSR.Toolkit.LinearCombination
public import OSR.Calculus
public import OSR.Expr
public import OSR.Registry
public import OSR.Rubi.C1.S1_1_3_4.Stated2
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.SubstitutionRule
public import OSR.Toolkit.PolyLog
public import OSR.Toolkit.RootSubstitution

@[expose] public section
noncomputable section

/-! # Rubi section 1.1.3.4: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S1_1_3_4

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Rubi.Stated.Common Filter Topology

theorem rule21_v2fractional_real : CRule.HoldsFX rule21.heads rule21 .real :=
  ⟨by simp [Supported, rule21.heads], fun _ _ => antiderivRecHoldsF_self (by decide)⟩

theorem rule21_v2fractional_complex : CRule.HoldsFX rule21.heads rule21 .complex :=
  ⟨by simp [Supported, rule21.heads], fun _ _ => antiderivRecHoldsF_self (by decide)⟩

end

/-! Rules whose substitution is `y = u ^ (1/k)`, `k` the denominator of an exponent. -/

section

open OSR OSR.Calculus OSR.FractionalPower

theorem rule26_substF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (K : PowerCalc I P)
    (A : PowerAlg I P) (L : PowerRoot P) (D : ReadsDenominator I) :
    AntiderivSubstHoldsF I P rule26.x rule26.conditions rule26.body rule26.result
      rule26.integrals rule26.substs :=
  antiderivSubstHoldsF_root K A D (.inr (.inl ⟨"e", by decide, by decide, fun _ hc => ne_zero_of_ne
  (hc _ (List.mem_of_getElem? (i := 6) rfl)), rfl, rfl⟩)) (by decide) (fun _ hc => (hc _
  (List.mem_of_getElem? (i := 3) rfl)).2)
    fun env hc q v y w r => .mul_right (.mul_right (.root_pow K r) (.pow (.app2 _ (.var rfl)
    (.root_param K r (ne_zero_of_ne (hc _ (List.mem_of_getElem? (i := 6) rfl))) (hc _
    (List.mem_of_getElem? (i := 1) rfl)))) (.var rfl) (by decide))) (.pow (.app2 _ (.var rfl)
    (.root_param K r (ne_zero_of_ne (hc _ (List.mem_of_getElem? (i := 6) rfl))) (hc _
    (List.mem_of_getElem? (i := 1) rfl)))) (.var rfl) (by decide))

theorem rule26_v2fractional_real : CRule.HoldsFX rule26.heads rule26 .real :=
  ⟨by simp [Supported, rule26.heads, Heads.denominator], fun E hE => rule26_substF (PowerCalc.realWith E)
    (Toolkit.PowerAlg.realWith E) (PowerRoot.realWith E)
    (hE Heads.denominator (by simp [rule26.heads]) _ rfl)⟩

theorem rule26_v2fractional_complex : CRule.HoldsFX rule26.heads rule26 .complex :=
  ⟨by simp [Supported, rule26.heads, Heads.denominator], fun E hE => rule26_substF (PowerCalc.complexWith E)
    (Toolkit.PowerAlg.complexWith E) (PowerRoot.complexWith E)
    (hE Heads.denominator (by simp [rule26.heads]) _ rfl)⟩

end

end OSR.Rubi.S1_1_3_4

/-! ### Results that are linear combinations of integrals -/

namespace OSR.Rubi.S1_1_3_4

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule43_linear [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule43.conditions rule43.body rule43.result rule43.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule43, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_false, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero] at hc hF ⊢
  generalize env "e" = e, env "m" = m, env "c" = c, env "d" = d, env "n" = n, env "q" = q,
      env "a" = a, env "b" = b at *
  obtain ⟨H1, ⟨k1, rfl⟩, Hg1, -, -, H2, H3, H4, H5, H6, H7, H8⟩ := hc
  obtain ⟨⟨H9, H10, H11⟩, H12, H13⟩ := hF
  have hp1 := L.int_pow (v := x) (e := (k1 : 𝕜)) (r := x ^ k1) k1 (L.pow.ne_zero _ _ H12)
      (by ring) (rfl)
  have hp2 := L.int_pow (v := e) (e := (k1 : 𝕜)) (r := e ^ k1) k1 (H2)
      (by ring) (rfl)
  have hz1 : e ^ (-k1) = (e ^ k1)⁻¹ := zpow_shift (n := k1) H2 (-1) 0 (by ring) (by simp only [zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hz2 : x ^ (-k1) = (x ^ k1)⁻¹ := zpow_shift (n := k1) (L.pow.ne_zero _ _ H10) (-1) 0 (by ring) (by simp only [zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hb1 : (e * x) ^ (-k1) = (e ^ k1)⁻¹ * (x ^ k1)⁻¹ := by
    rw [show e * x = e * x by ring, mul_zpow, hz1, hz2]
  have hp3 := L.shift (v := e * x) (e := m + -1 * (k1 : 𝕜)) (r := P.pow (e * x) m * ((e ^ k1)⁻¹
      * (x ^ k1)⁻¹)) 1 (-k1) H9 rfl
      (by push_cast; ring) (by rw [hb1]; simp only [zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2, hp3.2] at H11 H13 ⊢
  refine ⟨⟨⟨hp3.1, hp1.1, H11⟩, ⟨hp3.1, hp1.1, H11⟩, hp1.1, H13⟩, ⟨⟨hp2.1, H8⟩, hp2.1, H8⟩, ?_⟩
  have hx1 : e ^ k1 ≠ 0 := (zpow_ne_zero k1 H2)
  have hx2 : x ^ k1 ≠ 0 := (zpow_ne_zero k1 (L.pow.ne_zero _ _ H10))
  generalize P.pow (e * x) m = X1 at *
  generalize x ^ k1 = X2 at *
  generalize e ^ k1 = X3 at *
  generalize P.pow (c + d * X2) q = X4 at *
  generalize eD1 : a + b * X2 = D1 at *
  field_simp
  subst eD1
  ring

theorem rule43_v2fractional_real : CRule.HoldsFX rule43.heads rule43 .real :=
  ⟨by simp [Supported, rule43.heads], fun E _ => rule43_linear (Laws.realWith E)⟩

theorem rule43_v2fractional_complex : CRule.HoldsFX rule43.heads rule43 .complex :=
  ⟨by simp [Supported, rule43.heads], fun E _ => rule43_linear (Laws.complexWith E)⟩

theorem rule44_linear [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule44.conditions rule44.body rule44.result rule44.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule44, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_zero] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "n" = n, env "p" = p, env "c" = c, env "d" = d at *
  obtain ⟨H1, ⟨k1, rfl⟩, Hg1, Hg2, H2, H3, H4, H5⟩ := hc
  obtain ⟨⟨H6, H7⟩, H8, H9⟩ := hF
  have hp1 := L.int_pow (v := x) (e := (k1 : 𝕜)) (r := x ^ k1) k1 (L.pow.ne_zero _ _ H8)
      (by ring) (rfl)
  simp only [hp1.2] at H7 H9 ⊢
  have hp2 := L.shift (v := a + b * x ^ k1) (e := p + -1 * 1) (r := P.pow (a + b * x ^ k1) p
      * (a + b * x ^ k1)⁻¹) 1 (-1) H7 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp2.2]
  refine ⟨⟨⟨hp1.1, hp2.1⟩, ⟨hp1.1, hp2.1⟩, hp1.1, H9⟩, ⟨H5, H5⟩, ?_⟩
  have hx1 : a + b * x ^ k1 ≠ 0 := (L.pow.ne_zero _ _ H7)
  generalize x ^ k1 = X1 at *
  generalize P.pow (a + b * X1) p = X2 at *
  generalize eD1 : a + b * X1 = D1 at *
  generalize eD2 : c + d * X1 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rule44_v2fractional_real : CRule.HoldsFX rule44.heads rule44 .real :=
  ⟨by simp [Supported, rule44.heads], fun E _ => rule44_linear (Laws.realWith E)⟩

theorem rule44_v2fractional_complex : CRule.HoldsFX rule44.heads rule44 .complex :=
  ⟨by simp [Supported, rule44.heads], fun E _ => rule44_linear (Laws.complexWith E)⟩

end

end OSR.Rubi.S1_1_3_4
