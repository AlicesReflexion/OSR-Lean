module

public import OSR.Rubi.Stated.Common
public import OSR.Calculus
public import OSR.Expr
public import OSR.Registry
public import OSR.Rubi.C1.S1_1_3_4.Stated2
public import OSR.Toolkit.LinearCombination
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.ReductionFormula
public import OSR.Toolkit.RootSubstitution
public import OSR.Toolkit.SubstitutionRule
public import OSR.Toolkit.LawsWithHeads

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

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

/-- `rule39` where the denominators of the result are not zero. -/
def rule39_nondegenerate : CRule := {rule39 with
  id := rule39.id ++ "_nondegenerate"
  conditions := rule39.conditions ++ [.ne (.app2 .add (.app2 .add (.app2 .add (.var "m")
      (.app2 .mul (.var "n") (.var "p"))) (.app2 .mul (.var "n") (.var "q"))) (.int 1)) (.int 0)]}

/-- The heads `rule39_nondegenerate` uses, with their registered meanings. -/
noncomputable def rule39_nondegenerate.heads : List HeadSem := rule39.heads

theorem rule39_nondegenerate_reduction [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule39_nondegenerate.conditions rule39_nondegenerate.body
        rule39_nondegenerate.result rule39_nondegenerate.integrals := by
  refine L.reduction (derivative% rule39_nondegenerate) rfl (by decide) fun env hc x hF => ?_
  simp only [rule39_nondegenerate, rule39, List.cons_append, List.nil_append, Conds, CondVal, Doms,
    Dom, val, withHoles, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and, and_true,
    Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, Smooth] at hc hF ⊢
  generalize env "e" = e, env "m" = m, env "a" = a, env "b" = b, env "n" = n, env "p" = p,
      env "c" = c, env "d" = d, env "q" = q at *
  obtain ⟨H1, ⟨k1, rfl⟩, Hg1, Ho1, H2, H3, H4, H5, H6, H7, H8, H9, H10⟩ := hc
  obtain ⟨⟨H11, H12, H13⟩, H14, H15⟩ := hF
  have hp1 := L.int_pow (v := x) (e := (k1 : 𝕜)) (r := x ^ k1) k1 (L.pow.ne_zero _ _ H14)
      (by ring) (rfl)
  have hz1 : e ^ (2 * k1 - 1) = (e ^ k1) ^ 2
      * e⁻¹ := zpow_shift (n := k1) H2 2 (-1) (by ring) (by simp only [zpow_neg, zpow_ofNat,
      pow_one])
  have hp2 := L.int_pow (v := e) (e := 2 * (k1 : 𝕜) + -1 * 1) (r := (e ^ k1) ^ 2 * e⁻¹) (2
      * k1 - 1) (H2)
      (by push_cast; ring) (hz1)
  have hz2 : e ^ (1 - 2 * k1) = ((e ^ k1) ^ 2)⁻¹
      * e := zpow_shift (n := k1) H2 (-2) 1 (by ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hz3 : x ^ (1 - 2 * k1) = ((x ^ k1) ^ 2)⁻¹
      * x := zpow_shift (n := k1) (L.pow.ne_zero _ _ H12) (-2) 1 (by ring) (by simp only [zpow_neg,
      zpow_ofNat, pow_one])
  have hb1 : (e * x) ^ (1 - 2 * k1) = ((e ^ k1) ^ 2)⁻¹ * e * (((x ^ k1) ^ 2)⁻¹ * x) := by
    rw [show e * x = e * x by ring, mul_zpow, hz2, hz3]
  have hp3 := L.shift (v := e * x) (e := m + -1 * 2 * (k1 : 𝕜) + 1) (r := P.pow (e * x) m
      * (((e ^ k1) ^ 2)⁻¹ * e * (((x ^ k1) ^ 2)⁻¹ * x))) 1 (1 - 2 * k1) H11 rfl
      (by push_cast; ring) (by rw [hb1]; simp only [zpow_ofNat, pow_one])
  have hz4 : e ^ (2 * k1) = (e ^ k1) ^ 2 := zpow_shift (n := k1) H2 2 0 (by ring)
      (by simp only [zpow_ofNat, pow_zero, mul_one])
  have hp4 := L.int_pow (v := e) (e := 2 * (k1 : 𝕜)) (r := (e ^ k1) ^ 2) (2 * k1) (H2)
      (by push_cast; ring) (hz4)
  have hz5 : e ^ (-(2 * k1)) = ((e ^ k1) ^ 2)⁻¹ := zpow_shift (n := k1) H2 (-2) 0 (by ring)
      (by simp only [zpow_neg, zpow_ofNat, pow_zero, mul_one])
  have hz6 : x ^ (-(2 * k1)) = ((x ^ k1) ^ 2)⁻¹ := zpow_shift (n := k1) (L.pow.ne_zero _ _ H12)
      (-2) 0 (by ring) (by simp only [zpow_neg, zpow_ofNat, pow_zero, mul_one])
  have hb2 : (e * x) ^ (-(2 * k1)) = ((e ^ k1) ^ 2)⁻¹ * ((x ^ k1) ^ 2)⁻¹ := by
    rw [show e * x = e * x by ring, mul_zpow, hz5, hz6]
  have hp5 := L.shift (v := e * x) (e := m + -1 * 2 * (k1 : 𝕜) + 1 + -1) (r := P.pow (e * x) m
      * (((e ^ k1) ^ 2)⁻¹ * ((x ^ k1) ^ 2)⁻¹)) 1 (-(2 * k1)) H11 rfl
      (by push_cast; ring) (by rw [hb2]; simp only [zpow_ofNat, pow_one])
  have hz7 : x ^ (k1 - 1) = x ^ k1
      * x⁻¹ := zpow_shift (n := k1) (L.pow.ne_zero _ _ H12) 1 (-1) (by ring)
          (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp6 := L.int_pow (v := x) (e := (k1 : 𝕜) + -1) (r := x ^ k1
      * x⁻¹) (k1 - 1) ((L.pow.ne_zero _ _ H12))
      (by push_cast; ring) (hz7)
  have hp7 := L.shift (v := e * x) (e := m + -1 * 2 * (k1 : 𝕜)) (r := P.pow (e * x) m
      * (((e ^ k1) ^ 2)⁻¹ * ((x ^ k1) ^ 2)⁻¹)) 1 (-(2 * k1)) H11 rfl
      (by push_cast; ring) (by rw [hb2]; simp only [zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, hp6.2, hp7.2] at H13 H15 ⊢
  have hp8 := L.shift (v := a + b * x ^ k1) (e := p + 1) (r := P.pow (a + b * x ^ k1) p * (a + b
      * x ^ k1)) 1 1 H13 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp9 := L.shift (v := c + d * x ^ k1) (e := q + 1) (r := P.pow (c + d * x ^ k1) q * (c + d
      * x ^ k1)) 1 1 H15 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp10 := L.shift (v := a + b * x ^ k1) (e := p + 1 + -1) (r := P.pow (a + b
      * x ^ k1) p) 1 0 H13 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp11 := L.shift (v := c + d * x ^ k1) (e := q + 1 + -1) (r := P.pow (c + d
      * x ^ k1) q) 1 0 H15 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  simp only [hp8.2, hp9.2, hp10.2, hp11.2]
  have hn1 : m + p * (k1 : 𝕜) + q * (k1 : 𝕜) + 1 ≠ 0 := fun h => H10 (by linear_combination h)
  have hn2 : b * d * (m + (k1 : 𝕜) * (p + q) + 1) ≠ 0 := by
    rw [show b * d * (m + (k1 : 𝕜) * (p + q) + 1) = b * d * (m + p * (k1 : 𝕜) + q
        * (k1 : 𝕜) + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (H5) (H8)) (hn1)
  refine ⟨⟨⟨⟨hp7.1, hp1.1, H13⟩, hp1.1, H15⟩, hp1.1⟩, ⟨⟨⟨⟨⟨hp2.1, hp3.1⟩, hp1.1, hp8.1⟩, hp1.1,
      hp9.1⟩, hn2⟩, hp4.1, hn2⟩, ?_⟩
  have hx1 : e ^ k1 ≠ 0 := (zpow_ne_zero k1 H2)
  have hx2 : x ^ k1 ≠ 0 := (zpow_ne_zero k1 (L.pow.ne_zero _ _ H12))
  have hx3 : x ≠ 0 := (L.pow.ne_zero _ _ H12)
  have hn3 : m + (k1 : 𝕜) * (p + q) + 1 ≠ 0 := fun h => hn1 (by linear_combination h)
  generalize P.pow (e * x) m = X1 at *
  generalize x ^ k1 = X2 at *
  generalize e ^ k1 = X3 at *
  generalize P.pow (a + b * X2) p = X4 at *
  generalize P.pow (c + d * X2) q = X5 at *
  generalize eD1 : m + (k1 : 𝕜) * (p + q) + 1 = D1 at *
  field_simp
  subst eD1
  ring

theorem rule39_nondegenerate_v2fractional_real :
    CRule.HoldsFX rule39_nondegenerate.heads rule39_nondegenerate .real :=
  ⟨by simp [Supported, rule39_nondegenerate.heads, rule39.heads], fun E _ =>
    rule39_nondegenerate_reduction (Laws.realWith E)⟩

theorem rule39_nondegenerate_v2fractional_complex :
    CRule.HoldsFX rule39_nondegenerate.heads rule39_nondegenerate .complex :=
  ⟨by simp [Supported, rule39_nondegenerate.heads, rule39.heads], fun E _ =>
    rule39_nondegenerate_reduction (Laws.complexWith E)⟩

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

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule17_reduction [CharZero 𝕜] (L : Laws I P) (O : OrderLaws I) :
    AntiderivRecHoldsF I P "x" rule17.conditions rule17.body rule17.result rule17.integrals := by
  refine L.reduction (derivative% rule17) rfl (by decide) fun env hc x hF => ?_
  simp only [rule17, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, OfNat.ofNat_ne_zero, Smooth] at hc hF ⊢
  generalize env "e" = e, env "m" = m, env "a" = a, env "b" = b, env "n" = n, env "p" = p,
      env "c" = c, env "d" = d at *
  obtain ⟨H1, Ho1, -, -, -, -, -, -, -, -, -, -, -, -, H2, H3, H4, H5, H6, H7, H8⟩ := hc
  obtain ⟨⟨H9, H10, H11⟩, H12⟩ := hF
  have hp1 := L.shift (v := e * x) (e := m + 1) (r := P.pow (e * x) m * (e * x)) 1 1 H9 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp2 := L.shift (v := e * x) (e := m + 1 + -1) (r := P.pow (e * x) m) 1 0 H9 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp3 := L.shift (v := x) (e := n + -1) (r := P.pow x n * x⁻¹) 1 (-1) H10 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2, hp3.2]
  have hp4 := L.shift (v := a + b * P.pow x n) (e := p + 1) (r := P.pow (a + b * P.pow x n) p
      * (a + b * P.pow x n)) 1 1 H11 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp5 := L.shift (v := a + b * P.pow x n) (e := p + 1 + -1) (r := P.pow (a + b
      * P.pow x n) p) 1 0 H11 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  simp only [hp4.2, hp5.2]
  have hn1 : p + 1 ≠ 0 := fun h => O.combination _ _ _ _ 1 0 0 (by decide) Ho1 Ho1
      (by push_cast; linear_combination -h)
  have hn2 : a * b * e * n * (p + 1) ≠ 0 := by
    rw [show a * b * e * n * (p + 1) = a * b * e * n * (p + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (H4) (H5)) (H2)) (H6)) (hn1)
  have hn3 : a * b * n * (p + 1) ≠ 0 := by
    rw [show a * b * n * (p + 1) = a * b * n * (p + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (H4) (H5)) (H6)) (hn1)
  refine ⟨⟨H9, H10, hp4.1⟩, ⟨⟨⟨hp1.1, H10, hp4.1⟩, hn2⟩, hn3⟩, ?_⟩
  have hx1 : x ≠ 0 := (L.pow.ne_zero _ _ H10)
  have hn4 : p + 1 ≠ 0 := fun h => hn1 (by linear_combination h)
  generalize P.pow (e * x) m = X1 at *
  generalize P.pow x n = X2 at *
  generalize P.pow (a + b * X2) p = X3 at *
  generalize eD1 : p + 1 = D1 at *
  field_simp
  subst eD1
  ring

theorem rule17_v2fractional_real : CRule.HoldsFX rule17.heads rule17 .real :=
  ⟨by simp [Supported, rule17.heads], fun E _ =>
    rule17_reduction (Laws.realWith E) (.realWith E)⟩

theorem rule17_v2fractional_complex : CRule.HoldsFX rule17.heads rule17 .complex :=
  ⟨by simp [Supported, rule17.heads], fun E _ =>
    rule17_reduction (Laws.complexWith E) (.complexWith E)⟩

theorem rule18_reduction [CharZero 𝕜] (L : Laws I P) (O : OrderLaws I) :
    AntiderivRecHoldsF I P "x" rule18.conditions rule18.body rule18.result rule18.integrals := by
  refine L.reduction (derivative% rule18) rfl (by decide) fun env hc x hF => ?_
  simp only [rule18, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, OfNat.ofNat_ne_zero, Smooth] at hc hF ⊢
  generalize env "e" = e, env "m" = m, env "a1" = a1, env "b1" = b1, env "non2" = non2,
      env "p" = p, env "a2" = a2, env "b2" = b2, env "c" = c, env "d" = d, env "n" = n at *
  obtain ⟨rfl, hq1, Ho1, -, -, -, -, -, -, -, -, -, -, -, -, H1, H2, H3, H4, H5, H6, H7, H8, H9,
      H10⟩ := hc
  obtain rfl : a1 = -(a2 * b1) / b2 := (eq_div_iff (H7)).2 (by linear_combination hq1)
  obtain ⟨⟨⟨H11, H12, H13⟩, H14, H15⟩, H16⟩ := hF
  have hp1 := L.shift (v := x) (e := n) (r := P.pow x (n * 2⁻¹) ^ 2) 2 0 H12 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, mul_one])
  have hp2 := L.shift (v := e * x) (e := m + 1) (r := P.pow (e * x) m * (e * x)) 1 1 H11 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp3 := L.shift (v := e * x) (e := m + 1 + -1) (r := P.pow (e * x) m) 1 0 H11 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp4 := L.shift (v := x) (e := n * 2⁻¹ + -1) (r := P.pow x (n * 2⁻¹) * x⁻¹) 1 (-1) H12 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2]
  have hp5 := L.shift (v := -(a2 * b1) / b2 + b1 * P.pow x (n
      * 2⁻¹)) (e := p + 1) (r := P.pow (-(a2 * b1) / b2 + b1 * P.pow x (n * 2⁻¹)) p * (-(a2
      * b1) / b2 + b1 * P.pow x (n * 2⁻¹))) 1 1 H13 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp6 := L.shift (v := a2 + b2 * P.pow x (n * 2⁻¹)) (e := p + 1) (r := P.pow (a2 + b2
      * P.pow x (n * 2⁻¹)) p * (a2 + b2 * P.pow x (n * 2⁻¹))) 1 1 H15 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp7 := L.shift (v := -(a2 * b1) / b2 + b1 * P.pow x (n
      * 2⁻¹)) (e := p + 1 + -1) (r := P.pow (-(a2 * b1) / b2 + b1 * P.pow x (n
      * 2⁻¹)) p) 1 0 H13 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp8 := L.shift (v := a2 + b2 * P.pow x (n * 2⁻¹)) (e := p + 1 + -1) (r := P.pow (a2 + b2
      * P.pow x (n * 2⁻¹)) p) 1 0 H15 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  simp only [hp5.2, hp6.2, hp7.2, hp8.2]
  have hn1 : p + 1 ≠ 0 := fun h => O.combination _ _ _ _ 1 0 0 (by decide) Ho1 Ho1
      (by push_cast; linear_combination -h)
  have hn2 : -(a2 * b1) / b2 * a2 * b1 * b2 * e * n * (p + 1) ≠ 0 := by
    rw [show -(a2 * b1) / b2 * a2 * b1 * b2 * e * n * (p + 1) = (-1) * e * n * (p + 1) * a2 ^ 2
        * b1 ^ 2 by (field_simp)]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (H1))
        (H10)) (hn1)) (pow_ne_zero _ H6)) (pow_ne_zero _ H4)
  have hn3 : -(a2 * b1) / b2 * a2 * b1 * b2 * n * (p + 1) ≠ 0 := by
    rw [show -(a2 * b1) / b2 * a2 * b1 * b2 * n * (p + 1) = (-1) * n * (p + 1) * a2 ^ 2
        * b1 ^ 2 by (field_simp)]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (H10)) (hn1))
        (pow_ne_zero _ H6)) (pow_ne_zero _ H4)
  refine ⟨⟨⟨H11, H12, hp5.1⟩, H12, hp6.1⟩, ⟨⟨⟨⟨hp2.1, H12, hp5.1⟩, H12, hp6.1⟩, hn2⟩, hn3⟩, ?_⟩
  have hx1 : x ≠ 0 := (L.pow.ne_zero _ _ H12)
  have hn4 : p + 1 ≠ 0 := fun h => hn1 (by linear_combination h)
  generalize P.pow x (n * 2⁻¹) = X1 at *
  generalize P.pow (e * x) m = X2 at *
  generalize P.pow (-(a2 * b1) / b2 + b1 * X1) p = X3 at *
  generalize P.pow (a2 + b2 * X1) p = X4 at *
  generalize eD1 : p + 1 = D1 at *
  field_simp
  subst eD1
  ring

theorem rule18_v2fractional_real : CRule.HoldsFX rule18.heads rule18 .real :=
  ⟨by simp [Supported, rule18.heads], fun E _ =>
    rule18_reduction (Laws.realWith E) (.realWith E)⟩

theorem rule18_v2fractional_complex : CRule.HoldsFX rule18.heads rule18 .complex :=
  ⟨by simp [Supported, rule18.heads], fun E _ =>
    rule18_reduction (Laws.complexWith E) (.complexWith E)⟩

theorem rule27_reduction [CharZero 𝕜] (L : Laws I P) (O : OrderLaws I) :
    AntiderivRecHoldsF I P "x" rule27.conditions rule27.body rule27.result rule27.integrals := by
  refine L.reduction (derivative% rule27) rfl (by decide) fun env hc x hF => ?_
  simp only [rule27, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_zero, Smooth] at hc hF ⊢
  generalize env "e" = e, env "m" = m, env "a" = a, env "b" = b, env "n" = n, env "p" = p,
      env "c" = c, env "d" = d, env "q" = q at *
  obtain ⟨H1, ⟨k1, rfl⟩, Hg1, Ho1, Hg2, Hg3, H2, H3, H4, H5, H6, H7⟩ := hc
  obtain ⟨⟨H8, H9, H10⟩, H11, H12⟩ := hF
  have hp1 := L.int_pow (v := x) (e := (k1 : 𝕜)) (r := x ^ k1) k1 (L.pow.ne_zero _ _ H11)
      (by ring) (rfl)
  have hz1 : e ^ (k1 - 1) = e ^ k1
      * e⁻¹ := zpow_shift (n := k1) H2 1 (-1) (by ring) (by simp only [zpow_neg, zpow_ofNat,
      pow_one])
  have hp2 := L.int_pow (v := e) (e := (k1 : 𝕜) + -1 * 1) (r := e ^ k1 * e⁻¹) (k1 - 1) (H2)
      (by push_cast; ring) (hz1)
  have hz2 : e ^ (1 - k1) = (e ^ k1)⁻¹
      * e := zpow_shift (n := k1) H2 (-1) 1 (by ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hz3 : x ^ (1 - k1) = (x ^ k1)⁻¹
      * x := zpow_shift (n := k1) (L.pow.ne_zero _ _ H9) (-1) 1 (by ring) (by simp only [zpow_neg,
      zpow_ofNat, pow_one])
  have hb1 : (e * x) ^ (1 - k1) = (e ^ k1)⁻¹ * e * ((x ^ k1)⁻¹ * x) := by
    rw [show e * x = e * x by ring, mul_zpow, hz2, hz3]
  have hp3 := L.shift (v := e * x) (e := m + -1 * (k1 : 𝕜) + 1) (r := P.pow (e * x) m
      * ((e ^ k1)⁻¹ * e * ((x ^ k1)⁻¹ * x))) 1 (1 - k1) H8 rfl
      (by push_cast; ring) (by rw [hb1]; simp only [zpow_ofNat, pow_one])
  have hp4 := L.int_pow (v := e) (e := (k1 : 𝕜)) (r := e ^ k1) k1 (H2)
      (by ring) (rfl)
  have hz4 : e ^ (-k1) = (e ^ k1)⁻¹ := zpow_shift (n := k1) H2 (-1) 0 (by ring)
      (by simp only [zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hz5 : x ^ (-k1) = (x ^ k1)⁻¹ := zpow_shift (n := k1) (L.pow.ne_zero _ _ H9) (-1) 0 (by ring)
      (by simp only [zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hb2 : (e * x) ^ (-k1) = (e ^ k1)⁻¹ * (x ^ k1)⁻¹ := by
    rw [show e * x = e * x by ring, mul_zpow, hz4, hz5]
  have hp5 := L.shift (v := e * x) (e := m + -1 * (k1 : 𝕜) + 1 + -1) (r := P.pow (e * x) m
      * ((e ^ k1)⁻¹ * (x ^ k1)⁻¹)) 1 (-k1) H8 rfl
      (by push_cast; ring) (by rw [hb2]; simp only [zpow_ofNat, pow_one])
  have hz6 : x ^ (k1 - 1) = x ^ k1
      * x⁻¹ := zpow_shift (n := k1) (L.pow.ne_zero _ _ H9) 1 (-1) (by ring)
          (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp6 := L.int_pow (v := x) (e := (k1 : 𝕜) + -1) (r := x ^ k1
      * x⁻¹) (k1 - 1) ((L.pow.ne_zero _ _ H9))
      (by push_cast; ring) (hz6)
  have hp7 := L.shift (v := e * x) (e := m + -1 * (k1 : 𝕜)) (r := P.pow (e * x) m * ((e ^ k1)⁻¹
      * (x ^ k1)⁻¹)) 1 (-k1) H8 rfl
      (by push_cast; ring) (by rw [hb2]; simp only [zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, hp6.2, hp7.2] at H10 H12 ⊢
  have hp8 := L.shift (v := a + b * x ^ k1) (e := p + 1) (r := P.pow (a + b * x ^ k1) p * (a + b
      * x ^ k1)) 1 1 H10 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp9 := L.shift (v := a + b * x ^ k1) (e := p + 1 + -1) (r := P.pow (a + b
      * x ^ k1) p) 1 0 H10 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp10 := L.shift (v := c + d * x ^ k1) (e := q + -1) (r := P.pow (c + d * x ^ k1) q
      * (c + d * x ^ k1)⁻¹) 1 (-1) H12 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp11 := L.shift (v := c + d * x ^ k1) (e := q + -1 * 1) (r := P.pow (c + d * x ^ k1) q
      * (c + d * x ^ k1)⁻¹) 1 (-1) H12 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp8.2, hp9.2, hp10.2, hp11.2]
  have hn1 : p + 1 ≠ 0 := fun h => O.combination _ _ _ _ 1 0 0 (by decide) Ho1 Ho1
      (by push_cast; linear_combination -h)
  have hn2 : b * (k1 : 𝕜) * (p + 1) ≠ 0 := by
    rw [show b * (k1 : 𝕜) * (p + 1) = b * (k1 : 𝕜) * (p + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (H5) ((L.root_of_pos _ Hg1).2)) (hn1)
  refine ⟨⟨⟨⟨hp7.1, hp1.1, hp8.1⟩, hp1.1, hp11.1⟩, hp1.1⟩, ⟨⟨⟨⟨⟨hp2.1, hp3.1⟩, hp1.1, hp8.1⟩,
      hp1.1, H12⟩, hn2⟩, hp4.1, hn2⟩, ?_⟩
  have hx1 : e ^ k1 ≠ 0 := (zpow_ne_zero k1 H2)
  have hx2 : x ^ k1 ≠ 0 := (zpow_ne_zero k1 (L.pow.ne_zero _ _ H9))
  have hx3 : x ≠ 0 := (L.pow.ne_zero _ _ H9)
  have hx4 : (k1 : 𝕜) ≠ 0 := (L.root_of_pos _ Hg1).2
  have hx5 : c + d * x ^ k1 ≠ 0 := (L.pow.ne_zero _ _ H12)
  have hn3 : p + 1 ≠ 0 := fun h => hn1 (by linear_combination h)
  generalize P.pow (e * x) m = X1 at *
  generalize x ^ k1 = X2 at *
  generalize e ^ k1 = X3 at *
  generalize P.pow (a + b * X2) p = X4 at *
  generalize P.pow (c + d * X2) q = X5 at *
  generalize eD1 : c + d * X2 = D1 at *
  generalize eD2 : p + 1 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rule27_v2fractional_real : CRule.HoldsFX rule27.heads rule27 .real :=
  ⟨by simp [Supported, rule27.heads], fun E _ =>
    rule27_reduction (Laws.realWith E) (.realWith E)⟩

theorem rule27_v2fractional_complex : CRule.HoldsFX rule27.heads rule27 .complex :=
  ⟨by simp [Supported, rule27.heads], fun E _ =>
    rule27_reduction (Laws.complexWith E) (.complexWith E)⟩

theorem rule28_reduction [CharZero 𝕜] (L : Laws I P) (O : OrderLaws I) :
    AntiderivRecHoldsF I P "x" rule28.conditions rule28.body rule28.result rule28.integrals := by
  refine L.reduction (derivative% rule28) rfl (by decide) fun env hc x hF => ?_
  simp only [rule28, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, Smooth] at hc hF ⊢
  generalize env "e" = e, env "m" = m, env "a" = a, env "b" = b, env "n" = n, env "p" = p,
      env "c" = c, env "d" = d, env "q" = q at *
  obtain ⟨H1, ⟨k1, rfl⟩, Hg1, Ho1, Ho2, H2, H3, H4, H5, H6, H7⟩ := hc
  obtain ⟨⟨H8, H9, H10⟩, H11, H12⟩ := hF
  have hp1 := L.int_pow (v := x) (e := (k1 : 𝕜)) (r := x ^ k1) k1 (L.pow.ne_zero _ _ H11)
      (by ring) (rfl)
  have hp2 := L.shift (v := e * x) (e := m + 1) (r := P.pow (e * x) m * (e * x)) 1 1 H8 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp3 := L.shift (v := e * x) (e := m + 1 + -1) (r := P.pow (e * x) m) 1 0 H8 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hz1 : x ^ (k1 - 1) = x ^ k1
      * x⁻¹ := zpow_shift (n := k1) (L.pow.ne_zero _ _ H9) 1 (-1) (by ring)
          (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp4 := L.int_pow (v := x) (e := (k1 : 𝕜) + -1) (r := x ^ k1
      * x⁻¹) (k1 - 1) ((L.pow.ne_zero _ _ H9))
      (by push_cast; ring) (hz1)
  simp only [hp1.2, hp2.2, hp3.2, hp4.2] at H10 H12 ⊢
  have hp5 := L.shift (v := a + b * x ^ k1) (e := p + 1) (r := P.pow (a + b * x ^ k1) p * (a + b
      * x ^ k1)) 1 1 H10 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp6 := L.shift (v := c + d * x ^ k1) (e := q + -1 * 1) (r := P.pow (c + d * x ^ k1) q
      * (c + d * x ^ k1)⁻¹) 1 (-1) H12 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp7 := L.shift (v := a + b * x ^ k1) (e := p + 1 + -1) (r := P.pow (a + b
      * x ^ k1) p) 1 0 H10 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp8 := L.shift (v := c + d * x ^ k1) (e := q + -1 * 1 + -1) (r := P.pow (c + d * x ^ k1) q
      * ((c + d * x ^ k1) ^ 2)⁻¹) 1 (-2) H12 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp9 := L.shift (v := c + d * x ^ k1) (e := q + -1 * 2) (r := P.pow (c + d * x ^ k1) q
      * ((c + d * x ^ k1) ^ 2)⁻¹) 1 (-2) H12 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp5.2, hp6.2, hp7.2, hp8.2, hp9.2]
  have hn1 : p + 1 ≠ 0 := fun h => O.combination _ _ _ _ 1 0 0 (by decide) Ho1 Ho1
      (by push_cast; linear_combination -h)
  have hn2 : a * b * e * (k1 : 𝕜) * (p + 1) ≠ 0 := by
    rw [show a * b * e * (k1 : 𝕜) * (p + 1) = a * b * e * (k1 : 𝕜) * (p + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (H4) (H5)) (H2))
        ((L.root_of_pos _ Hg1).2)) (hn1)
  have hn3 : a * b * (k1 : 𝕜) * (p + 1) ≠ 0 := by
    rw [show a * b * (k1 : 𝕜) * (p + 1) = a * b * (k1 : 𝕜) * (p + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (H4) (H5)) ((L.root_of_pos _ Hg1).2)) (hn1)
  refine ⟨⟨⟨⟨H8, hp1.1, hp5.1⟩, hp1.1, hp9.1⟩, hp1.1⟩, ⟨⟨⟨⟨hp2.1, hp1.1, hp5.1⟩, hp1.1, hp6.1⟩,
      hn2⟩, hn3⟩, ?_⟩
  have hx1 : x ≠ 0 := (L.pow.ne_zero _ _ H9)
  have hx2 : (k1 : 𝕜) ≠ 0 := (L.root_of_pos _ Hg1).2
  have hx3 : c + d * x ^ k1 ≠ 0 := (L.pow.ne_zero _ _ H12)
  have hn4 : p + 1 ≠ 0 := fun h => hn1 (by linear_combination h)
  generalize P.pow (e * x) m = X1 at *
  generalize x ^ k1 = X2 at *
  generalize P.pow (a + b * X2) p = X3 at *
  generalize P.pow (c + d * X2) q = X4 at *
  generalize eD1 : c + d * X2 = D1 at *
  generalize eD2 : p + 1 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rule28_v2fractional_real : CRule.HoldsFX rule28.heads rule28 .real :=
  ⟨by simp [Supported, rule28.heads], fun E _ =>
    rule28_reduction (Laws.realWith E) (.realWith E)⟩

theorem rule28_v2fractional_complex : CRule.HoldsFX rule28.heads rule28 .complex :=
  ⟨by simp [Supported, rule28.heads], fun E _ =>
    rule28_reduction (Laws.complexWith E) (.complexWith E)⟩

theorem rule29_reduction [CharZero 𝕜] (L : Laws I P) (O : OrderLaws I) :
    AntiderivRecHoldsF I P "x" rule29.conditions rule29.body rule29.result rule29.integrals := by
  refine L.reduction (derivative% rule29) rfl (by decide) fun env hc x hF => ?_
  simp only [rule29, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_zero,
    Smooth] at hc hF ⊢
  generalize env "e" = e, env "m" = m, env "a" = a, env "b" = b, env "n" = n, env "p" = p,
      env "c" = c, env "d" = d, env "q" = q at *
  obtain ⟨H1, ⟨k1, rfl⟩, Hg1, Ho1, Hg2, Ho2, H2, H3, H4, H5, H6, H7, H8⟩ := hc
  obtain ⟨⟨H9, H10, H11⟩, H12, H13⟩ := hF
  have hp1 := L.int_pow (v := x) (e := (k1 : 𝕜)) (r := x ^ k1) k1 (L.pow.ne_zero _ _ H12)
      (by ring) (rfl)
  have hp2 := L.shift (v := e * x) (e := m + 1) (r := P.pow (e * x) m * (e * x)) 1 1 H9 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp3 := L.shift (v := e * x) (e := m + 1 + -1) (r := P.pow (e * x) m) 1 0 H9 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hz1 : x ^ (k1 - 1) = x ^ k1
      * x⁻¹ := zpow_shift (n := k1) (L.pow.ne_zero _ _ H10) 1 (-1) (by ring)
          (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp4 := L.int_pow (v := x) (e := (k1 : 𝕜) + -1) (r := x ^ k1
      * x⁻¹) (k1 - 1) ((L.pow.ne_zero _ _ H10))
      (by push_cast; ring) (hz1)
  simp only [hp1.2, hp2.2, hp3.2, hp4.2] at H11 H13 ⊢
  have hp5 := L.shift (v := a + b * x ^ k1) (e := p + 1) (r := P.pow (a + b * x ^ k1) p * (a + b
      * x ^ k1)) 1 1 H11 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp6 := L.shift (v := a + b * x ^ k1) (e := p + 1 + -1) (r := P.pow (a + b
      * x ^ k1) p) 1 0 H11 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp7 := L.shift (v := c + d * x ^ k1) (e := q + -1) (r := P.pow (c + d * x ^ k1) q * (c + d
      * x ^ k1)⁻¹) 1 (-1) H13 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp8 := L.shift (v := c + d * x ^ k1) (e := q + -1 * 1) (r := P.pow (c + d * x ^ k1) q
      * (c + d * x ^ k1)⁻¹) 1 (-1) H13 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp5.2, hp6.2, hp7.2, hp8.2]
  have hn1 : p + 1 ≠ 0 := fun h => O.combination _ _ _ _ 1 0 0 (by decide) Ho1 Ho1
      (by push_cast; linear_combination -h)
  have hn2 : a * e * (k1 : 𝕜) * (p + 1) ≠ 0 := by
    rw [show a * e * (k1 : 𝕜) * (p + 1) = a * e * (k1 : 𝕜) * (p + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (H4) (H2)) ((L.root_of_pos _ Hg1).2)) (hn1)
  have hn3 : a * (k1 : 𝕜) * (p + 1) ≠ 0 := by
    rw [show a * (k1 : 𝕜) * (p + 1) = a * (k1 : 𝕜) * (p + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (H4) ((L.root_of_pos _ Hg1).2)) (hn1)
  refine ⟨⟨⟨⟨H9, hp1.1, hp5.1⟩, hp1.1, hp8.1⟩, hp1.1⟩, ⟨⟨⟨⟨hp2.1, hp1.1, hp5.1⟩, hp1.1, H13⟩, hn2⟩,
      hn3⟩, ?_⟩
  have hx1 : x ≠ 0 := (L.pow.ne_zero _ _ H10)
  have hx2 : (k1 : 𝕜) ≠ 0 := (L.root_of_pos _ Hg1).2
  have hx3 : c + d * x ^ k1 ≠ 0 := (L.pow.ne_zero _ _ H13)
  have hn4 : p + 1 ≠ 0 := fun h => hn1 (by linear_combination h)
  generalize P.pow (e * x) m = X1 at *
  generalize x ^ k1 = X2 at *
  generalize P.pow (a + b * X2) p = X3 at *
  generalize P.pow (c + d * X2) q = X4 at *
  generalize eD1 : c + d * X2 = D1 at *
  generalize eD2 : p + 1 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rule29_v2fractional_real : CRule.HoldsFX rule29.heads rule29 .real :=
  ⟨by simp [Supported, rule29.heads], fun E _ =>
    rule29_reduction (Laws.realWith E) (.realWith E)⟩

theorem rule29_v2fractional_complex : CRule.HoldsFX rule29.heads rule29 .complex :=
  ⟨by simp [Supported, rule29.heads], fun E _ =>
    rule29_reduction (Laws.complexWith E) (.complexWith E)⟩

theorem rule30_reduction [CharZero 𝕜] (L : Laws I P) (O : OrderLaws I) :
    AntiderivRecHoldsF I P "x" rule30.conditions rule30.body rule30.result rule30.integrals := by
  refine L.reduction (derivative% rule30) rfl (by decide) fun env hc x hF => ?_
  simp only [rule30, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, Smooth] at hc hF ⊢
  generalize env "e" = e, env "m" = m, env "a" = a, env "b" = b, env "n" = n, env "p" = p,
      env "c" = c, env "d" = d, env "q" = q at *
  obtain ⟨H1, ⟨k1, rfl⟩, Hg1, Ho1, Ho2, H2, H3, H4, H5, H6, H7, H8⟩ := hc
  obtain ⟨⟨H9, H10, H11⟩, H12, H13⟩ := hF
  have hp1 := L.int_pow (v := x) (e := (k1 : 𝕜)) (r := x ^ k1) k1 (L.pow.ne_zero _ _ H12)
      (by ring) (rfl)
  have hz1 : e ^ (2 * k1 - 1) = (e ^ k1) ^ 2
      * e⁻¹ := zpow_shift (n := k1) H2 2 (-1) (by ring) (by simp only [zpow_neg, zpow_ofNat,
      pow_one])
  have hp2 := L.int_pow (v := e) (e := 2 * (k1 : 𝕜) + -1 * 1) (r := (e ^ k1) ^ 2 * e⁻¹) (2
      * k1 - 1) (H2)
      (by push_cast; ring) (hz1)
  have hz2 : e ^ (1 - 2 * k1) = ((e ^ k1) ^ 2)⁻¹
      * e := zpow_shift (n := k1) H2 (-2) 1 (by ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hz3 : x ^ (1 - 2 * k1) = ((x ^ k1) ^ 2)⁻¹
      * x := zpow_shift (n := k1) (L.pow.ne_zero _ _ H10) (-2) 1 (by ring) (by simp only [zpow_neg,
      zpow_ofNat, pow_one])
  have hb1 : (e * x) ^ (1 - 2 * k1) = ((e ^ k1) ^ 2)⁻¹ * e * (((x ^ k1) ^ 2)⁻¹ * x) := by
    rw [show e * x = e * x by ring, mul_zpow, hz2, hz3]
  have hp3 := L.shift (v := e * x) (e := m + -1 * 2 * (k1 : 𝕜) + 1) (r := P.pow (e * x) m
      * (((e ^ k1) ^ 2)⁻¹ * e * (((x ^ k1) ^ 2)⁻¹ * x))) 1 (1 - 2 * k1) H9 rfl
      (by push_cast; ring) (by rw [hb1]; simp only [zpow_ofNat, pow_one])
  have hz4 : e ^ (2 * k1) = (e ^ k1) ^ 2 := zpow_shift (n := k1) H2 2 0 (by ring)
      (by simp only [zpow_ofNat, pow_zero, mul_one])
  have hp4 := L.int_pow (v := e) (e := 2 * (k1 : 𝕜)) (r := (e ^ k1) ^ 2) (2 * k1) (H2)
      (by push_cast; ring) (hz4)
  have hz5 : e ^ (-(2 * k1)) = ((e ^ k1) ^ 2)⁻¹ := zpow_shift (n := k1) H2 (-2) 0 (by ring)
      (by simp only [zpow_neg, zpow_ofNat, pow_zero, mul_one])
  have hz6 : x ^ (-(2 * k1)) = ((x ^ k1) ^ 2)⁻¹ := zpow_shift (n := k1) (L.pow.ne_zero _ _ H10)
      (-2) 0 (by ring) (by simp only [zpow_neg, zpow_ofNat, pow_zero, mul_one])
  have hb2 : (e * x) ^ (-(2 * k1)) = ((e ^ k1) ^ 2)⁻¹ * ((x ^ k1) ^ 2)⁻¹ := by
    rw [show e * x = e * x by ring, mul_zpow, hz5, hz6]
  have hp5 := L.shift (v := e * x) (e := m + -1 * 2 * (k1 : 𝕜) + 1 + -1) (r := P.pow (e * x) m
      * (((e ^ k1) ^ 2)⁻¹ * ((x ^ k1) ^ 2)⁻¹)) 1 (-(2 * k1)) H9 rfl
      (by push_cast; ring) (by rw [hb2]; simp only [zpow_ofNat, pow_one])
  have hz7 : x ^ (k1 - 1) = x ^ k1
      * x⁻¹ := zpow_shift (n := k1) (L.pow.ne_zero _ _ H10) 1 (-1) (by ring)
          (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp6 := L.int_pow (v := x) (e := (k1 : 𝕜) + -1) (r := x ^ k1
      * x⁻¹) (k1 - 1) ((L.pow.ne_zero _ _ H10))
      (by push_cast; ring) (hz7)
  have hp7 := L.shift (v := e * x) (e := m + -1 * 2 * (k1 : 𝕜)) (r := P.pow (e * x) m
      * (((e ^ k1) ^ 2)⁻¹ * ((x ^ k1) ^ 2)⁻¹)) 1 (-(2 * k1)) H9 rfl
      (by push_cast; ring) (by rw [hb2]; simp only [zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, hp6.2, hp7.2] at H11 H13 ⊢
  have hp8 := L.shift (v := a + b * x ^ k1) (e := p + 1) (r := P.pow (a + b * x ^ k1) p * (a + b
      * x ^ k1)) 1 1 H11 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp9 := L.shift (v := c + d * x ^ k1) (e := q + 1) (r := P.pow (c + d * x ^ k1) q * (c + d
      * x ^ k1)) 1 1 H13 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp10 := L.shift (v := a + b * x ^ k1) (e := p + 1 + -1) (r := P.pow (a + b
      * x ^ k1) p) 1 0 H11 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp11 := L.shift (v := c + d * x ^ k1) (e := q + 1 + -1) (r := P.pow (c + d
      * x ^ k1) q) 1 0 H13 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  simp only [hp8.2, hp9.2, hp10.2, hp11.2]
  have hn1 : a * d - b * c ≠ 0 := fun h => H1 (by linear_combination -1 * h)
  have hn2 : p + 1 ≠ 0 := fun h => O.combination _ _ _ _ 1 0 0 (by decide) Ho1 Ho1
      (by push_cast; linear_combination -h)
  have hn3 : b * (k1 : 𝕜) * (b * c + -1 * a * d) * (p + 1) ≠ 0 := by
    rw [show b * (k1 : 𝕜) * (b * c + -1 * a * d) * (p + 1) = (-1) * (a * d - b * c) * b
        * (k1 : 𝕜) * (p + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (hn1)) (H5))
        ((L.root_of_pos _ Hg1).2)) (hn2)
  refine ⟨⟨⟨⟨hp7.1, hp1.1, hp8.1⟩, hp1.1, H13⟩, hp1.1⟩, ⟨⟨⟨⟨⟨hp2.1, hp3.1⟩, hp1.1, hp8.1⟩, hp1.1,
      hp9.1⟩, hn3⟩, hp4.1, hn3⟩, ?_⟩
  have hx1 : e ^ k1 ≠ 0 := (zpow_ne_zero k1 H2)
  have hx2 : x ^ k1 ≠ 0 := (zpow_ne_zero k1 (L.pow.ne_zero _ _ H10))
  have hx3 : x ≠ 0 := (L.pow.ne_zero _ _ H10)
  have hx4 : (k1 : 𝕜) ≠ 0 := (L.root_of_pos _ Hg1).2
  have hn4 : p + 1 ≠ 0 := fun h => hn2 (by linear_combination h)
  generalize P.pow (e * x) m = X1 at *
  generalize x ^ k1 = X2 at *
  generalize e ^ k1 = X3 at *
  generalize P.pow (a + b * X2) p = X4 at *
  generalize P.pow (c + d * X2) q = X5 at *
  generalize eD1 : b * c + -1 * a * d = D1 at *
  generalize eD2 : p + 1 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rule30_v2fractional_real : CRule.HoldsFX rule30.heads rule30 .real :=
  ⟨by simp [Supported, rule30.heads], fun E _ =>
    rule30_reduction (Laws.realWith E) (.realWith E)⟩

theorem rule30_v2fractional_complex : CRule.HoldsFX rule30.heads rule30 .complex :=
  ⟨by simp [Supported, rule30.heads], fun E _ =>
    rule30_reduction (Laws.complexWith E) (.complexWith E)⟩

theorem rule31_reduction [CharZero 𝕜] (L : Laws I P) (O : OrderLaws I) :
    AntiderivRecHoldsF I P "x" rule31.conditions rule31.body rule31.result rule31.integrals := by
  refine L.reduction (derivative% rule31) rfl (by decide) fun env hc x hF => ?_
  simp only [rule31, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_zero, Smooth] at hc hF ⊢
  generalize env "e" = e, env "m" = m, env "a" = a, env "b" = b, env "n" = n, env "p" = p,
      env "c" = c, env "d" = d, env "q" = q at *
  obtain ⟨H1, ⟨k1, rfl⟩, Hg1, Ho1, Ho2, Hg2, H2, H3, H4, H5, H6, H7, H8⟩ := hc
  obtain ⟨⟨H9, H10, H11⟩, H12, H13⟩ := hF
  have hp1 := L.int_pow (v := x) (e := (k1 : 𝕜)) (r := x ^ k1) k1 (L.pow.ne_zero _ _ H12)
      (by ring) (rfl)
  have hz1 : e ^ (k1 - 1) = e ^ k1
      * e⁻¹ := zpow_shift (n := k1) H2 1 (-1) (by ring) (by simp only [zpow_neg, zpow_ofNat,
      pow_one])
  have hp2 := L.int_pow (v := e) (e := (k1 : 𝕜) + -1 * 1) (r := e ^ k1 * e⁻¹) (k1 - 1) (H2)
      (by push_cast; ring) (hz1)
  have hz2 : e ^ (1 - k1) = (e ^ k1)⁻¹
      * e := zpow_shift (n := k1) H2 (-1) 1 (by ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hz3 : x ^ (1 - k1) = (x ^ k1)⁻¹
      * x := zpow_shift (n := k1) (L.pow.ne_zero _ _ H10) (-1) 1 (by ring) (by simp only [zpow_neg,
      zpow_ofNat, pow_one])
  have hb1 : (e * x) ^ (1 - k1) = (e ^ k1)⁻¹ * e * ((x ^ k1)⁻¹ * x) := by
    rw [show e * x = e * x by ring, mul_zpow, hz2, hz3]
  have hp3 := L.shift (v := e * x) (e := m + -1 * (k1 : 𝕜) + 1) (r := P.pow (e * x) m
      * ((e ^ k1)⁻¹ * e * ((x ^ k1)⁻¹ * x))) 1 (1 - k1) H9 rfl
      (by push_cast; ring) (by rw [hb1]; simp only [zpow_ofNat, pow_one])
  have hp4 := L.int_pow (v := e) (e := (k1 : 𝕜)) (r := e ^ k1) k1 (H2)
      (by ring) (rfl)
  have hz4 : e ^ (-k1) = (e ^ k1)⁻¹ := zpow_shift (n := k1) H2 (-1) 0 (by ring)
      (by simp only [zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hz5 : x ^ (-k1) = (x ^ k1)⁻¹ := zpow_shift (n := k1) (L.pow.ne_zero _ _ H10) (-1) 0
      (by ring) (by simp only [zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hb2 : (e * x) ^ (-k1) = (e ^ k1)⁻¹ * (x ^ k1)⁻¹ := by
    rw [show e * x = e * x by ring, mul_zpow, hz4, hz5]
  have hp5 := L.shift (v := e * x) (e := m + -1 * (k1 : 𝕜) + 1 + -1) (r := P.pow (e * x) m
      * ((e ^ k1)⁻¹ * (x ^ k1)⁻¹)) 1 (-k1) H9 rfl
      (by push_cast; ring) (by rw [hb2]; simp only [zpow_ofNat, pow_one])
  have hz6 : x ^ (k1 - 1) = x ^ k1
      * x⁻¹ := zpow_shift (n := k1) (L.pow.ne_zero _ _ H10) 1 (-1) (by ring)
          (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp6 := L.int_pow (v := x) (e := (k1 : 𝕜) + -1) (r := x ^ k1
      * x⁻¹) (k1 - 1) ((L.pow.ne_zero _ _ H10))
      (by push_cast; ring) (hz6)
  have hp7 := L.shift (v := e * x) (e := m + -1 * (k1 : 𝕜)) (r := P.pow (e * x) m * ((e ^ k1)⁻¹
      * (x ^ k1)⁻¹)) 1 (-k1) H9 rfl
      (by push_cast; ring) (by rw [hb2]; simp only [zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, hp6.2, hp7.2] at H11 H13 ⊢
  have hp8 := L.shift (v := a + b * x ^ k1) (e := p + 1) (r := P.pow (a + b * x ^ k1) p * (a + b
      * x ^ k1)) 1 1 H11 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp9 := L.shift (v := c + d * x ^ k1) (e := q + 1) (r := P.pow (c + d * x ^ k1) q * (c + d
      * x ^ k1)) 1 1 H13 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp10 := L.shift (v := a + b * x ^ k1) (e := p + 1 + -1) (r := P.pow (a + b
      * x ^ k1) p) 1 0 H11 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp11 := L.shift (v := c + d * x ^ k1) (e := q + 1 + -1) (r := P.pow (c + d
      * x ^ k1) q) 1 0 H13 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  simp only [hp8.2, hp9.2, hp10.2, hp11.2]
  have hn1 : a * d - b * c ≠ 0 := fun h => H1 (by linear_combination -1 * h)
  have hn2 : p + 1 ≠ 0 := fun h => O.combination _ _ _ _ 1 0 0 (by decide) Ho1 Ho1
      (by push_cast; linear_combination -h)
  have hn3 : (k1 : 𝕜) * (b * c + -1 * a * d) * (p + 1) ≠ 0 := by
    rw [show (k1 : 𝕜) * (b * c + -1 * a * d) * (p + 1) = (-1) * (a * d - b * c) * (k1 : 𝕜)
        * (p + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (hn1)) ((L.root_of_pos _ Hg1).2))
        (hn2)
  refine ⟨⟨⟨⟨hp7.1, hp1.1, hp8.1⟩, hp1.1, H13⟩, hp1.1⟩, ⟨⟨⟨⟨⟨hp2.1, hp3.1⟩, hp1.1, hp8.1⟩, hp1.1,
      hp9.1⟩, hn3⟩, hp4.1, hn3⟩, ?_⟩
  have hx1 : e ^ k1 ≠ 0 := (zpow_ne_zero k1 H2)
  have hx2 : x ^ k1 ≠ 0 := (zpow_ne_zero k1 (L.pow.ne_zero _ _ H10))
  have hx3 : x ≠ 0 := (L.pow.ne_zero _ _ H10)
  have hx4 : (k1 : 𝕜) ≠ 0 := (L.root_of_pos _ Hg1).2
  have hn4 : p + 1 ≠ 0 := fun h => hn2 (by linear_combination h)
  generalize P.pow (e * x) m = X1 at *
  generalize x ^ k1 = X2 at *
  generalize e ^ k1 = X3 at *
  generalize P.pow (a + b * X2) p = X4 at *
  generalize P.pow (c + d * X2) q = X5 at *
  generalize eD1 : b * c + -1 * a * d = D1 at *
  generalize eD2 : p + 1 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rule31_v2fractional_real : CRule.HoldsFX rule31.heads rule31 .real :=
  ⟨by simp [Supported, rule31.heads], fun E _ =>
    rule31_reduction (Laws.realWith E) (.realWith E)⟩

theorem rule31_v2fractional_complex : CRule.HoldsFX rule31.heads rule31 .complex :=
  ⟨by simp [Supported, rule31.heads], fun E _ =>
    rule31_reduction (Laws.complexWith E) (.complexWith E)⟩

theorem rule32_reduction [CharZero 𝕜] (L : Laws I P) (O : OrderLaws I) :
    AntiderivRecHoldsF I P "x" rule32.conditions rule32.body rule32.result rule32.integrals := by
  refine L.reduction (derivative% rule32) rfl (by decide) fun env hc x hF => ?_
  simp only [rule32, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, Smooth] at hc hF ⊢
  generalize env "e" = e, env "m" = m, env "a" = a, env "b" = b, env "n" = n, env "p" = p,
      env "c" = c, env "d" = d, env "q" = q at *
  obtain ⟨H1, ⟨k1, rfl⟩, Hg1, Ho1, H2, H3, H4, H5, H6, H7, H8⟩ := hc
  obtain ⟨⟨H9, H10, H11⟩, H12, H13⟩ := hF
  have hp1 := L.int_pow (v := x) (e := (k1 : 𝕜)) (r := x ^ k1) k1 (L.pow.ne_zero _ _ H12)
      (by ring) (rfl)
  have hp2 := L.shift (v := e * x) (e := m + 1) (r := P.pow (e * x) m * (e * x)) 1 1 H9 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp3 := L.shift (v := e * x) (e := m + 1 + -1) (r := P.pow (e * x) m) 1 0 H9 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hz1 : x ^ (k1 - 1) = x ^ k1
      * x⁻¹ := zpow_shift (n := k1) (L.pow.ne_zero _ _ H10) 1 (-1) (by ring)
          (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp4 := L.int_pow (v := x) (e := (k1 : 𝕜) + -1) (r := x ^ k1
      * x⁻¹) (k1 - 1) ((L.pow.ne_zero _ _ H10))
      (by push_cast; ring) (hz1)
  simp only [hp1.2, hp2.2, hp3.2, hp4.2] at H11 H13 ⊢
  have hp5 := L.shift (v := a + b * x ^ k1) (e := p + 1) (r := P.pow (a + b * x ^ k1) p * (a + b
      * x ^ k1)) 1 1 H11 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp6 := L.shift (v := c + d * x ^ k1) (e := q + 1) (r := P.pow (c + d * x ^ k1) q * (c + d
      * x ^ k1)) 1 1 H13 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp7 := L.shift (v := a + b * x ^ k1) (e := p + 1 + -1) (r := P.pow (a + b
      * x ^ k1) p) 1 0 H11 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp8 := L.shift (v := c + d * x ^ k1) (e := q + 1 + -1) (r := P.pow (c + d
      * x ^ k1) q) 1 0 H13 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  simp only [hp5.2, hp6.2, hp7.2, hp8.2]
  have hn1 : a * d - b * c ≠ 0 := fun h => H1 (by linear_combination -1 * h)
  have hn2 : p + 1 ≠ 0 := fun h => O.combination _ _ _ _ 1 0 0 (by decide) Ho1 Ho1
      (by push_cast; linear_combination -h)
  have hn3 : a * e * (k1 : 𝕜) * (b * c + -1 * a * d) * (p + 1) ≠ 0 := by
    rw [show a * e * (k1 : 𝕜) * (b * c + -1 * a * d) * (p + 1) = (-1) * (a * d - b * c) * a * e
        * (k1 : 𝕜) * (p + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (hn1))
        (H4)) (H2)) ((L.root_of_pos _ Hg1).2)) (hn2)
  have hn4 : a * (k1 : 𝕜) * (b * c + -1 * a * d) * (p + 1) ≠ 0 := by
    rw [show a * (k1 : 𝕜) * (b * c + -1 * a * d) * (p + 1) = (-1) * (a * d - b * c) * a
        * (k1 : 𝕜) * (p + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (hn1)) (H4))
        ((L.root_of_pos _ Hg1).2)) (hn2)
  refine ⟨⟨⟨⟨H9, hp1.1, hp5.1⟩, hp1.1, H13⟩, hp1.1⟩, ⟨⟨⟨⟨hp2.1, hp1.1, hp5.1⟩, hp1.1, hp6.1⟩, hn3⟩,
      hn4⟩, ?_⟩
  have hx1 : x ≠ 0 := (L.pow.ne_zero _ _ H10)
  have hx2 : (k1 : 𝕜) ≠ 0 := (L.root_of_pos _ Hg1).2
  have hn5 : p + 1 ≠ 0 := fun h => hn2 (by linear_combination h)
  generalize P.pow (e * x) m = X1 at *
  generalize x ^ k1 = X2 at *
  generalize P.pow (a + b * X2) p = X3 at *
  generalize P.pow (c + d * X2) q = X4 at *
  generalize eD1 : b * c + -1 * a * d = D1 at *
  generalize eD2 : p + 1 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rule32_v2fractional_real : CRule.HoldsFX rule32.heads rule32 .real :=
  ⟨by simp [Supported, rule32.heads], fun E _ =>
    rule32_reduction (Laws.realWith E) (.realWith E)⟩

theorem rule32_v2fractional_complex : CRule.HoldsFX rule32.heads rule32 .complex :=
  ⟨by simp [Supported, rule32.heads], fun E _ =>
    rule32_reduction (Laws.complexWith E) (.complexWith E)⟩

theorem rule33_reduction [CharZero 𝕜] (L : Laws I P) (O : OrderLaws I) :
    AntiderivRecHoldsF I P "x" rule33.conditions rule33.body rule33.result rule33.integrals := by
  refine L.reduction (derivative% rule33) rfl (by decide) fun env hc x hF => ?_
  simp only [rule33, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_zero, Smooth] at hc hF ⊢
  generalize env "e" = e, env "m" = m, env "a" = a, env "b" = b, env "n" = n, env "p" = p,
      env "c" = c, env "d" = d, env "q" = q at *
  obtain ⟨H1, ⟨k1, rfl⟩, Hg1, Hg2, Ho1, Hg3, H2, H3, H4, H5, H6⟩ := hc
  obtain ⟨⟨H7, H8, H9⟩, H10, H11⟩ := hF
  have hp1 := L.int_pow (v := x) (e := (k1 : 𝕜)) (r := x ^ k1) k1 (L.pow.ne_zero _ _ H10)
      (by ring) (rfl)
  have hp2 := L.shift (v := e * x) (e := m + 1) (r := P.pow (e * x) m * (e * x)) 1 1 H7 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp3 := L.int_pow (v := e) (e := (k1 : 𝕜)) (r := e ^ k1) k1 (H2)
      (by ring) (rfl)
  have hp4 := L.shift (v := e * x) (e := m + 1 + -1) (r := P.pow (e * x) m) 1 0 H7 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hz1 : x ^ (k1 - 1) = x ^ k1
      * x⁻¹ := zpow_shift (n := k1) (L.pow.ne_zero _ _ H8) 1 (-1) (by ring)
          (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp5 := L.int_pow (v := x) (e := (k1 : 𝕜) + -1) (r := x ^ k1
      * x⁻¹) (k1 - 1) ((L.pow.ne_zero _ _ H8))
      (by push_cast; ring) (hz1)
  have hb1 : (e * x) ^ k1 = e ^ k1 * x ^ k1 := by
    rw [show e * x = e * x by ring, mul_zpow]
  have hp6 := L.shift (v := e * x) (e := m + (k1 : 𝕜)) (r := P.pow (e * x) m * (e ^ k1
      * x ^ k1)) 1 k1 H7 rfl
      (by push_cast; ring) (by rw [hb1]; simp only [zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, hp6.2] at H9 H11 ⊢
  have hp7 := L.shift (v := a + b * x ^ k1) (e := p + -1) (r := P.pow (a + b * x ^ k1) p * (a + b
      * x ^ k1)⁻¹) 1 (-1) H9 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp8 := L.shift (v := c + d * x ^ k1) (e := q + -1) (r := P.pow (c + d * x ^ k1) q * (c + d
      * x ^ k1)⁻¹) 1 (-1) H11 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp9 := L.shift (v := a + b * x ^ k1) (e := p + -1 * 1) (r := P.pow (a + b * x ^ k1) p
      * (a + b * x ^ k1)⁻¹) 1 (-1) H9 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp10 := L.shift (v := c + d * x ^ k1) (e := q + -1 * 1) (r := P.pow (c + d * x ^ k1) q
      * (c + d * x ^ k1)⁻¹) 1 (-1) H11 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp7.2, hp8.2, hp9.2, hp10.2]
  have hn1 : m + 1 ≠ 0 := fun h => O.combination _ _ _ _ 1 0 0 (by decide) Ho1 Ho1
      (by push_cast; linear_combination -h)
  have hn2 : e * (m + 1) ≠ 0 := by
    rw [show e * (m + 1) = e * (m + 1) by ring]
    exact mul_ne_zero (H2) (hn1)
  have hn3 : e ^ k1 * (m + 1) ≠ 0 := by
    rw [show e ^ k1 * (m + 1) = e ^ k1 * (m + 1) by ring]
    exact mul_ne_zero ((zpow_ne_zero k1 H2)) (hn1)
  refine ⟨⟨⟨⟨hp6.1, hp1.1, hp9.1⟩, hp1.1, hp10.1⟩, hp1.1⟩, ⟨⟨⟨⟨hp2.1, hp1.1, H9⟩, hp1.1, H11⟩,
      hn2⟩, hp3.1, hn3⟩, ?_⟩
  have hx1 : e ^ k1 ≠ 0 := (zpow_ne_zero k1 H2)
  have hx2 : x ≠ 0 := (L.pow.ne_zero _ _ H8)
  have hx3 : a + b * x ^ k1 ≠ 0 := (L.pow.ne_zero _ _ H9)
  have hx4 : c + d * x ^ k1 ≠ 0 := (L.pow.ne_zero _ _ H11)
  have hn4 : m + 1 ≠ 0 := fun h => hn1 (by linear_combination h)
  generalize P.pow (e * x) m = X1 at *
  generalize x ^ k1 = X2 at *
  generalize e ^ k1 = X3 at *
  generalize P.pow (a + b * X2) p = X4 at *
  generalize P.pow (c + d * X2) q = X5 at *
  generalize eD1 : a + b * X2 = D1 at *
  generalize eD2 : c + d * X2 = D2 at *
  generalize eD3 : m + 1 = D3 at *
  field_simp
  subst eD1 eD2 eD3
  ring

theorem rule33_v2fractional_real : CRule.HoldsFX rule33.heads rule33 .real :=
  ⟨by simp [Supported, rule33.heads], fun E _ =>
    rule33_reduction (Laws.realWith E) (.realWith E)⟩

theorem rule33_v2fractional_complex : CRule.HoldsFX rule33.heads rule33 .complex :=
  ⟨by simp [Supported, rule33.heads], fun E _ =>
    rule33_reduction (Laws.complexWith E) (.complexWith E)⟩

theorem rule34_reduction [CharZero 𝕜] (L : Laws I P) (O : OrderLaws I) :
    AntiderivRecHoldsF I P "x" rule34.conditions rule34.body rule34.result rule34.integrals := by
  refine L.reduction (derivative% rule34) rfl (by decide) fun env hc x hF => ?_
  simp only [rule34, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, Smooth] at hc hF ⊢
  generalize env "e" = e, env "m" = m, env "a" = a, env "b" = b, env "n" = n, env "p" = p,
      env "c" = c, env "d" = d, env "q" = q at *
  obtain ⟨H1, ⟨k1, rfl⟩, Hg1, Ho1, Ho2, H2, H3, H4, H5, H6, H7⟩ := hc
  obtain ⟨⟨H8, H9, H10⟩, H11, H12⟩ := hF
  have hp1 := L.int_pow (v := x) (e := (k1 : 𝕜)) (r := x ^ k1) k1 (L.pow.ne_zero _ _ H11)
      (by ring) (rfl)
  have hp2 := L.shift (v := e * x) (e := m + 1) (r := P.pow (e * x) m * (e * x)) 1 1 H8 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp3 := L.int_pow (v := e) (e := (k1 : 𝕜)) (r := e ^ k1) k1 (H2)
      (by ring) (rfl)
  have hp4 := L.shift (v := e * x) (e := m + 1 + -1) (r := P.pow (e * x) m) 1 0 H8 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hz1 : x ^ (k1 - 1) = x ^ k1
      * x⁻¹ := zpow_shift (n := k1) (L.pow.ne_zero _ _ H9) 1 (-1) (by ring)
          (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp5 := L.int_pow (v := x) (e := (k1 : 𝕜) + -1) (r := x ^ k1
      * x⁻¹) (k1 - 1) ((L.pow.ne_zero _ _ H9))
      (by push_cast; ring) (hz1)
  have hb1 : (e * x) ^ k1 = e ^ k1 * x ^ k1 := by
    rw [show e * x = e * x by ring, mul_zpow]
  have hp6 := L.shift (v := e * x) (e := m + (k1 : 𝕜)) (r := P.pow (e * x) m * (e ^ k1
      * x ^ k1)) 1 k1 H8 rfl
      (by push_cast; ring) (by rw [hb1]; simp only [zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, hp6.2] at H10 H12 ⊢
  have hp7 := L.shift (v := a + b * x ^ k1) (e := p + 1) (r := P.pow (a + b * x ^ k1) p * (a + b
      * x ^ k1)) 1 1 H10 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp8 := L.shift (v := c + d * x ^ k1) (e := q + -1 * 1) (r := P.pow (c + d * x ^ k1) q
      * (c + d * x ^ k1)⁻¹) 1 (-1) H12 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp9 := L.shift (v := a + b * x ^ k1) (e := p + 1 + -1) (r := P.pow (a + b
      * x ^ k1) p) 1 0 H10 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp10 := L.shift (v := c + d * x ^ k1) (e := q + -1 * 1 + -1) (r := P.pow (c + d
      * x ^ k1) q * ((c + d * x ^ k1) ^ 2)⁻¹) 1 (-2) H12 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp11 := L.shift (v := c + d * x ^ k1) (e := q + -1 * 2) (r := P.pow (c + d * x ^ k1) q
      * ((c + d * x ^ k1) ^ 2)⁻¹) 1 (-2) H12 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp7.2, hp8.2, hp9.2, hp10.2, hp11.2]
  have hn1 : m + 1 ≠ 0 := fun h => O.combination _ _ _ _ 1 0 0 (by decide) Ho2 Ho2
      (by push_cast; linear_combination -h)
  have hn2 : a * e * (m + 1) ≠ 0 := by
    rw [show a * e * (m + 1) = a * e * (m + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (H3) (H2)) (hn1)
  have hn3 : a * e ^ k1 * (m + 1) ≠ 0 := by
    rw [show a * e ^ k1 * (m + 1) = e ^ k1 * a * (m + 1) by ring]
    exact mul_ne_zero (mul_ne_zero ((zpow_ne_zero k1 H2)) (H3)) (hn1)
  refine ⟨⟨⟨⟨hp6.1, hp1.1, H10⟩, hp1.1, hp11.1⟩, hp1.1⟩, ⟨⟨⟨⟨hp2.1, hp1.1, hp7.1⟩, hp1.1, hp8.1⟩,
      hn2⟩, hp3.1, hn3⟩, ?_⟩
  have hx1 : e ^ k1 ≠ 0 := (zpow_ne_zero k1 H2)
  have hx2 : x ≠ 0 := (L.pow.ne_zero _ _ H9)
  have hx3 : c + d * x ^ k1 ≠ 0 := (L.pow.ne_zero _ _ H12)
  have hn4 : m + 1 ≠ 0 := fun h => hn1 (by linear_combination h)
  generalize P.pow (e * x) m = X1 at *
  generalize x ^ k1 = X2 at *
  generalize e ^ k1 = X3 at *
  generalize P.pow (a + b * X2) p = X4 at *
  generalize P.pow (c + d * X2) q = X5 at *
  generalize eD1 : c + d * X2 = D1 at *
  generalize eD2 : m + 1 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rule34_v2fractional_real : CRule.HoldsFX rule34.heads rule34 .real :=
  ⟨by simp [Supported, rule34.heads], fun E _ =>
    rule34_reduction (Laws.realWith E) (.realWith E)⟩

theorem rule34_v2fractional_complex : CRule.HoldsFX rule34.heads rule34 .complex :=
  ⟨by simp [Supported, rule34.heads], fun E _ =>
    rule34_reduction (Laws.complexWith E) (.complexWith E)⟩

theorem rule35_reduction [CharZero 𝕜] (L : Laws I P) (O : OrderLaws I) :
    AntiderivRecHoldsF I P "x" rule35.conditions rule35.body rule35.result rule35.integrals := by
  refine L.reduction (derivative% rule35) rfl (by decide) fun env hc x hF => ?_
  simp only [rule35, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_zero, Smooth] at hc hF ⊢
  generalize env "e" = e, env "m" = m, env "a" = a, env "b" = b, env "n" = n, env "p" = p,
      env "c" = c, env "d" = d, env "q" = q at *
  obtain ⟨H1, ⟨k1, rfl⟩, Hg1, Hg2, Ho1, Ho2, H2, H3, H4, H5, H6, H7, H8⟩ := hc
  obtain ⟨⟨H9, H10, H11⟩, H12, H13⟩ := hF
  have hp1 := L.int_pow (v := x) (e := (k1 : 𝕜)) (r := x ^ k1) k1 (L.pow.ne_zero _ _ H12)
      (by ring) (rfl)
  have hp2 := L.shift (v := e * x) (e := m + 1) (r := P.pow (e * x) m * (e * x)) 1 1 H9 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp3 := L.int_pow (v := e) (e := (k1 : 𝕜)) (r := e ^ k1) k1 (H2)
      (by ring) (rfl)
  have hp4 := L.shift (v := e * x) (e := m + 1 + -1) (r := P.pow (e * x) m) 1 0 H9 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hz1 : x ^ (k1 - 1) = x ^ k1
      * x⁻¹ := zpow_shift (n := k1) (L.pow.ne_zero _ _ H10) 1 (-1) (by ring)
          (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp5 := L.int_pow (v := x) (e := (k1 : 𝕜) + -1) (r := x ^ k1
      * x⁻¹) (k1 - 1) ((L.pow.ne_zero _ _ H10))
      (by push_cast; ring) (hz1)
  have hb1 : (e * x) ^ k1 = e ^ k1 * x ^ k1 := by
    rw [show e * x = e * x by ring, mul_zpow]
  have hp6 := L.shift (v := e * x) (e := m + (k1 : 𝕜)) (r := P.pow (e * x) m * (e ^ k1
      * x ^ k1)) 1 k1 H9 rfl
      (by push_cast; ring) (by rw [hb1]; simp only [zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, hp6.2] at H11 H13 ⊢
  have hp7 := L.shift (v := a + b * x ^ k1) (e := p + 1) (r := P.pow (a + b * x ^ k1) p * (a + b
      * x ^ k1)) 1 1 H11 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp8 := L.shift (v := a + b * x ^ k1) (e := p + 1 + -1) (r := P.pow (a + b
      * x ^ k1) p) 1 0 H11 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp9 := L.shift (v := c + d * x ^ k1) (e := q + -1) (r := P.pow (c + d * x ^ k1) q * (c + d
      * x ^ k1)⁻¹) 1 (-1) H13 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp10 := L.shift (v := c + d * x ^ k1) (e := q + -1 * 1) (r := P.pow (c + d * x ^ k1) q
      * (c + d * x ^ k1)⁻¹) 1 (-1) H13 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp7.2, hp8.2, hp9.2, hp10.2]
  have hn1 : m + 1 ≠ 0 := fun h => O.combination _ _ _ _ 1 0 0 (by decide) Ho2 Ho2
      (by push_cast; linear_combination -h)
  have hn2 : a * e * (m + 1) ≠ 0 := by
    rw [show a * e * (m + 1) = a * e * (m + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (H3) (H2)) (hn1)
  have hn3 : a * e ^ k1 * (m + 1) ≠ 0 := by
    rw [show a * e ^ k1 * (m + 1) = e ^ k1 * a * (m + 1) by ring]
    exact mul_ne_zero (mul_ne_zero ((zpow_ne_zero k1 H2)) (H3)) (hn1)
  refine ⟨⟨⟨⟨hp6.1, hp1.1, H11⟩, hp1.1, hp10.1⟩, hp1.1⟩, ⟨⟨⟨⟨hp2.1, hp1.1, hp7.1⟩, hp1.1, H13⟩,
      hn2⟩, hp3.1, hn3⟩, ?_⟩
  have hx1 : e ^ k1 ≠ 0 := (zpow_ne_zero k1 H2)
  have hx2 : x ≠ 0 := (L.pow.ne_zero _ _ H10)
  have hx3 : c + d * x ^ k1 ≠ 0 := (L.pow.ne_zero _ _ H13)
  have hn4 : m + 1 ≠ 0 := fun h => hn1 (by linear_combination h)
  generalize P.pow (e * x) m = X1 at *
  generalize x ^ k1 = X2 at *
  generalize e ^ k1 = X3 at *
  generalize P.pow (a + b * X2) p = X4 at *
  generalize P.pow (c + d * X2) q = X5 at *
  generalize eD1 : c + d * X2 = D1 at *
  generalize eD2 : m + 1 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rule35_v2fractional_real : CRule.HoldsFX rule35.heads rule35 .real :=
  ⟨by simp [Supported, rule35.heads], fun E _ =>
    rule35_reduction (Laws.realWith E) (.realWith E)⟩

theorem rule35_v2fractional_complex : CRule.HoldsFX rule35.heads rule35 .complex :=
  ⟨by simp [Supported, rule35.heads], fun E _ =>
    rule35_reduction (Laws.complexWith E) (.complexWith E)⟩

/-- `rule36` where the denominators of the result are not zero. -/
def rule36_nondegenerate : CRule := {rule36 with
  id := rule36.id ++ "_nondegenerate"
  conditions := rule36.conditions ++ [.ne (.app2 .add (.app2 .add (.app2 .add (.var "m")
      (.app2 .mul (.var "n") (.var "p"))) (.app2 .mul (.var "n") (.var "q"))) (.int 1)) (.int 0)]}

/-- The heads `rule36_nondegenerate` uses, with their registered meanings. -/
noncomputable def rule36_nondegenerate.heads : List HeadSem := rule36.heads

theorem rule36_nondegenerate_reduction [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule36_nondegenerate.conditions rule36_nondegenerate.body
        rule36_nondegenerate.result rule36_nondegenerate.integrals := by
  refine L.reduction (derivative% rule36_nondegenerate) rfl (by decide) fun env hc x hF => ?_
  simp only [rule36_nondegenerate, rule36, List.cons_append, List.nil_append, Conds, CondVal, Doms,
    Dom, val, withHoles, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and, and_true,
    Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_zero,
    Smooth] at hc hF ⊢
  generalize env "e" = e, env "m" = m, env "a" = a, env "b" = b, env "n" = n, env "p" = p,
      env "c" = c, env "d" = d, env "q" = q at *
  obtain ⟨H1, ⟨k1, rfl⟩, Hg1, Hg2, Hg3, H2, H3, H4, H5, H6, H7, H8⟩ := hc
  obtain ⟨⟨H9, H10, H11⟩, H12, H13⟩ := hF
  have hp1 := L.int_pow (v := x) (e := (k1 : 𝕜)) (r := x ^ k1) k1 (L.pow.ne_zero _ _ H12)
      (by ring) (rfl)
  have hp2 := L.shift (v := e * x) (e := m + 1) (r := P.pow (e * x) m * (e * x)) 1 1 H9 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp3 := L.shift (v := e * x) (e := m + 1 + -1) (r := P.pow (e * x) m) 1 0 H9 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hz1 : x ^ (k1 - 1) = x ^ k1
      * x⁻¹ := zpow_shift (n := k1) (L.pow.ne_zero _ _ H10) 1 (-1) (by ring)
          (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp4 := L.int_pow (v := x) (e := (k1 : 𝕜) + -1) (r := x ^ k1
      * x⁻¹) (k1 - 1) ((L.pow.ne_zero _ _ H10))
      (by push_cast; ring) (hz1)
  simp only [hp1.2, hp2.2, hp3.2, hp4.2] at H11 H13 ⊢
  have hp5 := L.shift (v := a + b * x ^ k1) (e := p + -1) (r := P.pow (a + b * x ^ k1) p * (a + b
      * x ^ k1)⁻¹) 1 (-1) H11 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp6 := L.shift (v := c + d * x ^ k1) (e := q + -1) (r := P.pow (c + d * x ^ k1) q * (c + d
      * x ^ k1)⁻¹) 1 (-1) H13 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp7 := L.shift (v := a + b * x ^ k1) (e := p + -1 * 1) (r := P.pow (a + b * x ^ k1) p
      * (a + b * x ^ k1)⁻¹) 1 (-1) H11 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp8 := L.shift (v := c + d * x ^ k1) (e := q + -1 * 1) (r := P.pow (c + d * x ^ k1) q
      * (c + d * x ^ k1)⁻¹) 1 (-1) H13 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp5.2, hp6.2, hp7.2, hp8.2]
  have hn1 : m + p * (k1 : 𝕜) + q * (k1 : 𝕜) + 1 ≠ 0 := fun h => H8 (by linear_combination h)
  have hn2 : e * (m + (k1 : 𝕜) * (p + q) + 1) ≠ 0 := by
    rw [show e * (m + (k1 : 𝕜) * (p + q) + 1) = e * (m + p * (k1 : 𝕜) + q * (k1 : 𝕜) + 1) by ring]
    exact mul_ne_zero (H2) (hn1)
  have hn3 : m + (k1 : 𝕜) * (p + q) + 1 ≠ 0 := fun h => hn1 (by linear_combination h)
  refine ⟨⟨⟨⟨H9, hp1.1, hp7.1⟩, hp1.1, hp8.1⟩, hp1.1⟩, ⟨⟨⟨⟨hp2.1, hp1.1, H11⟩, hp1.1, H13⟩, hn2⟩,
      hn3⟩, ?_⟩
  have hx1 : x ≠ 0 := (L.pow.ne_zero _ _ H10)
  have hx2 : a + b * x ^ k1 ≠ 0 := (L.pow.ne_zero _ _ H11)
  have hx3 : c + d * x ^ k1 ≠ 0 := (L.pow.ne_zero _ _ H13)
  generalize P.pow (e * x) m = X1 at *
  generalize x ^ k1 = X2 at *
  generalize P.pow (a + b * X2) p = X3 at *
  generalize P.pow (c + d * X2) q = X4 at *
  generalize eD1 : a + b * X2 = D1 at *
  generalize eD2 : c + d * X2 = D2 at *
  generalize eD3 : m + (k1 : 𝕜) * (p + q) + 1 = D3 at *
  field_simp
  subst eD1 eD2 eD3
  ring

theorem rule36_nondegenerate_v2fractional_real :
    CRule.HoldsFX rule36_nondegenerate.heads rule36_nondegenerate .real :=
  ⟨by simp [Supported, rule36_nondegenerate.heads, rule36.heads], fun E _ =>
    rule36_nondegenerate_reduction (Laws.realWith E)⟩

theorem rule36_nondegenerate_v2fractional_complex :
    CRule.HoldsFX rule36_nondegenerate.heads rule36_nondegenerate .complex :=
  ⟨by simp [Supported, rule36_nondegenerate.heads, rule36.heads], fun E _ =>
    rule36_nondegenerate_reduction (Laws.complexWith E)⟩

/-- `rule37` where the denominators of the result are not zero. -/
def rule37_nondegenerate : CRule := {rule37 with
  id := rule37.id ++ "_nondegenerate"
  conditions := rule37.conditions ++ [.ne (.app2 .add (.app2 .add (.app2 .add (.var "m")
      (.app2 .mul (.var "n") (.var "p"))) (.app2 .mul (.var "n") (.var "q"))) (.int 1)) (.int 0)]}

/-- The heads `rule37_nondegenerate` uses, with their registered meanings. -/
noncomputable def rule37_nondegenerate.heads : List HeadSem := rule37.heads

theorem rule37_nondegenerate_reduction [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule37_nondegenerate.conditions rule37_nondegenerate.body
        rule37_nondegenerate.result rule37_nondegenerate.integrals := by
  refine L.reduction (derivative% rule37_nondegenerate) rfl (by decide) fun env hc x hF => ?_
  simp only [rule37_nondegenerate, rule37, List.cons_append, List.nil_append, Conds, CondVal, Doms,
    Dom, val, withHoles, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and, and_true,
    Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, Smooth] at hc hF ⊢
  generalize env "e" = e, env "m" = m, env "a" = a, env "b" = b, env "n" = n, env "p" = p,
      env "c" = c, env "d" = d, env "q" = q at *
  obtain ⟨H1, ⟨k1, rfl⟩, Hg1, Ho1, H2, H3, H4, H5, H6, H7, H8, H9⟩ := hc
  obtain ⟨⟨H10, H11, H12⟩, H13, H14⟩ := hF
  have hp1 := L.int_pow (v := x) (e := (k1 : 𝕜)) (r := x ^ k1) k1 (L.pow.ne_zero _ _ H13)
      (by ring) (rfl)
  have hp2 := L.shift (v := e * x) (e := m + 1) (r := P.pow (e * x) m * (e * x)) 1 1 H10 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp3 := L.shift (v := e * x) (e := m + 1 + -1) (r := P.pow (e * x) m) 1 0 H10 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hz1 : x ^ (k1 - 1) = x ^ k1
      * x⁻¹ := zpow_shift (n := k1) (L.pow.ne_zero _ _ H11) 1 (-1) (by ring)
          (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp4 := L.int_pow (v := x) (e := (k1 : 𝕜) + -1) (r := x ^ k1
      * x⁻¹) (k1 - 1) ((L.pow.ne_zero _ _ H11))
      (by push_cast; ring) (hz1)
  simp only [hp1.2, hp2.2, hp3.2, hp4.2] at H12 H14 ⊢
  have hp5 := L.shift (v := a + b * x ^ k1) (e := p + 1) (r := P.pow (a + b * x ^ k1) p * (a + b
      * x ^ k1)) 1 1 H12 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp6 := L.shift (v := c + d * x ^ k1) (e := q + -1 * 1) (r := P.pow (c + d * x ^ k1) q
      * (c + d * x ^ k1)⁻¹) 1 (-1) H14 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp7 := L.shift (v := a + b * x ^ k1) (e := p + 1 + -1) (r := P.pow (a + b
      * x ^ k1) p) 1 0 H12 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp8 := L.shift (v := c + d * x ^ k1) (e := q + -1 * 1 + -1) (r := P.pow (c + d * x ^ k1) q
      * ((c + d * x ^ k1) ^ 2)⁻¹) 1 (-2) H14 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp9 := L.shift (v := c + d * x ^ k1) (e := q + -1 * 2) (r := P.pow (c + d * x ^ k1) q
      * ((c + d * x ^ k1) ^ 2)⁻¹) 1 (-2) H14 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp5.2, hp6.2, hp7.2, hp8.2, hp9.2]
  have hn1 : m + p * (k1 : 𝕜) + q * (k1 : 𝕜) + 1 ≠ 0 := fun h => H9 (by linear_combination h)
  have hn2 : b * e * (m + (k1 : 𝕜) * (p + q) + 1) ≠ 0 := by
    rw [show b * e * (m + (k1 : 𝕜) * (p + q) + 1) = b * e * (m + p * (k1 : 𝕜) + q
        * (k1 : 𝕜) + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (H5) (H2)) (hn1)
  have hn3 : b * (m + (k1 : 𝕜) * (p + q) + 1) ≠ 0 := by
    rw [show b * (m + (k1 : 𝕜) * (p + q) + 1) = b * (m + p * (k1 : 𝕜) + q * (k1 : 𝕜) + 1) by ring]
    exact mul_ne_zero (H5) (hn1)
  refine ⟨⟨⟨⟨H10, hp1.1, H12⟩, hp1.1, hp9.1⟩, hp1.1⟩, ⟨⟨⟨⟨hp2.1, hp1.1, hp5.1⟩, hp1.1, hp6.1⟩,
      hn2⟩, hn3⟩, ?_⟩
  have hx1 : x ≠ 0 := (L.pow.ne_zero _ _ H11)
  have hx2 : c + d * x ^ k1 ≠ 0 := (L.pow.ne_zero _ _ H14)
  have hn4 : m + (k1 : 𝕜) * (p + q) + 1 ≠ 0 := fun h => hn1 (by linear_combination h)
  generalize P.pow (e * x) m = X1 at *
  generalize x ^ k1 = X2 at *
  generalize P.pow (a + b * X2) p = X3 at *
  generalize P.pow (c + d * X2) q = X4 at *
  generalize eD1 : c + d * X2 = D1 at *
  generalize eD2 : m + (k1 : 𝕜) * (p + q) + 1 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rule37_nondegenerate_v2fractional_real :
    CRule.HoldsFX rule37_nondegenerate.heads rule37_nondegenerate .real :=
  ⟨by simp [Supported, rule37_nondegenerate.heads, rule37.heads], fun E _ =>
    rule37_nondegenerate_reduction (Laws.realWith E)⟩

theorem rule37_nondegenerate_v2fractional_complex :
    CRule.HoldsFX rule37_nondegenerate.heads rule37_nondegenerate .complex :=
  ⟨by simp [Supported, rule37_nondegenerate.heads, rule37.heads], fun E _ =>
    rule37_nondegenerate_reduction (Laws.complexWith E)⟩

/-- `rule38` where the denominators of the result are not zero. -/
def rule38_nondegenerate : CRule := {rule38 with
  id := rule38.id ++ "_nondegenerate"
  conditions := rule38.conditions ++ [.ne (.app2 .add (.app2 .add (.app2 .add (.var "m")
      (.app2 .mul (.var "n") (.var "p"))) (.app2 .mul (.var "n") (.var "q"))) (.int 1)) (.int 0)]}

/-- The heads `rule38_nondegenerate` uses, with their registered meanings. -/
noncomputable def rule38_nondegenerate.heads : List HeadSem := rule38.heads

theorem rule38_nondegenerate_reduction [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule38_nondegenerate.conditions rule38_nondegenerate.body
        rule38_nondegenerate.result rule38_nondegenerate.integrals := by
  refine L.reduction (derivative% rule38_nondegenerate) rfl (by decide) fun env hc x hF => ?_
  simp only [rule38_nondegenerate, rule38, List.cons_append, List.nil_append, Conds, CondVal, Doms,
    Dom, val, withHoles, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and, and_true,
    Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_zero, Smooth] at hc hF ⊢
  generalize env "e" = e, env "m" = m, env "a" = a, env "b" = b, env "n" = n, env "p" = p,
      env "c" = c, env "d" = d, env "q" = q at *
  obtain ⟨H1, ⟨k1, rfl⟩, Hg1, Hg2, Hg3, H2, H3, H4, H5, H6, H7, H8, H9⟩ := hc
  obtain ⟨⟨H10, H11, H12⟩, H13, H14⟩ := hF
  have hp1 := L.int_pow (v := x) (e := (k1 : 𝕜)) (r := x ^ k1) k1 (L.pow.ne_zero _ _ H13)
      (by ring) (rfl)
  have hz1 : e ^ (k1 - 1) = e ^ k1
      * e⁻¹ := zpow_shift (n := k1) H2 1 (-1) (by ring) (by simp only [zpow_neg, zpow_ofNat,
      pow_one])
  have hp2 := L.int_pow (v := e) (e := (k1 : 𝕜) + -1 * 1) (r := e ^ k1 * e⁻¹) (k1 - 1) (H2)
      (by push_cast; ring) (hz1)
  have hz2 : e ^ (1 - k1) = (e ^ k1)⁻¹
      * e := zpow_shift (n := k1) H2 (-1) 1 (by ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hz3 : x ^ (1 - k1) = (x ^ k1)⁻¹
      * x := zpow_shift (n := k1) (L.pow.ne_zero _ _ H11) (-1) 1 (by ring) (by simp only [zpow_neg,
      zpow_ofNat, pow_one])
  have hb1 : (e * x) ^ (1 - k1) = (e ^ k1)⁻¹ * e * ((x ^ k1)⁻¹ * x) := by
    rw [show e * x = e * x by ring, mul_zpow, hz2, hz3]
  have hp3 := L.shift (v := e * x) (e := m + -1 * (k1 : 𝕜) + 1) (r := P.pow (e * x) m
      * ((e ^ k1)⁻¹ * e * ((x ^ k1)⁻¹ * x))) 1 (1 - k1) H10 rfl
      (by push_cast; ring) (by rw [hb1]; simp only [zpow_ofNat, pow_one])
  have hp4 := L.int_pow (v := e) (e := (k1 : 𝕜)) (r := e ^ k1) k1 (H2)
      (by ring) (rfl)
  have hz4 : e ^ (-k1) = (e ^ k1)⁻¹ := zpow_shift (n := k1) H2 (-1) 0 (by ring)
      (by simp only [zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hz5 : x ^ (-k1) = (x ^ k1)⁻¹ := zpow_shift (n := k1) (L.pow.ne_zero _ _ H11) (-1) 0
      (by ring) (by simp only [zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hb2 : (e * x) ^ (-k1) = (e ^ k1)⁻¹ * (x ^ k1)⁻¹ := by
    rw [show e * x = e * x by ring, mul_zpow, hz4, hz5]
  have hp5 := L.shift (v := e * x) (e := m + -1 * (k1 : 𝕜) + 1 + -1) (r := P.pow (e * x) m
      * ((e ^ k1)⁻¹ * (x ^ k1)⁻¹)) 1 (-k1) H10 rfl
      (by push_cast; ring) (by rw [hb2]; simp only [zpow_ofNat, pow_one])
  have hz6 : x ^ (k1 - 1) = x ^ k1
      * x⁻¹ := zpow_shift (n := k1) (L.pow.ne_zero _ _ H11) 1 (-1) (by ring)
          (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp6 := L.int_pow (v := x) (e := (k1 : 𝕜) + -1) (r := x ^ k1
      * x⁻¹) (k1 - 1) ((L.pow.ne_zero _ _ H11))
      (by push_cast; ring) (hz6)
  have hp7 := L.shift (v := e * x) (e := m + -1 * (k1 : 𝕜)) (r := P.pow (e * x) m * ((e ^ k1)⁻¹
      * (x ^ k1)⁻¹)) 1 (-k1) H10 rfl
      (by push_cast; ring) (by rw [hb2]; simp only [zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, hp6.2, hp7.2] at H12 H14 ⊢
  have hp8 := L.shift (v := a + b * x ^ k1) (e := p + 1) (r := P.pow (a + b * x ^ k1) p * (a + b
      * x ^ k1)) 1 1 H12 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp9 := L.shift (v := a + b * x ^ k1) (e := p + 1 + -1) (r := P.pow (a + b
      * x ^ k1) p) 1 0 H12 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp10 := L.shift (v := c + d * x ^ k1) (e := q + -1) (r := P.pow (c + d * x ^ k1) q
      * (c + d * x ^ k1)⁻¹) 1 (-1) H14 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp11 := L.shift (v := c + d * x ^ k1) (e := q + -1 * 1) (r := P.pow (c + d * x ^ k1) q
      * (c + d * x ^ k1)⁻¹) 1 (-1) H14 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp8.2, hp9.2, hp10.2, hp11.2]
  have hn1 : m + p * (k1 : 𝕜) + q * (k1 : 𝕜) + 1 ≠ 0 := fun h => H9 (by linear_combination h)
  have hn2 : b * (m + (k1 : 𝕜) * (p + q) + 1) ≠ 0 := by
    rw [show b * (m + (k1 : 𝕜) * (p + q) + 1) = b * (m + p * (k1 : 𝕜) + q * (k1 : 𝕜) + 1) by ring]
    exact mul_ne_zero (H5) (hn1)
  refine ⟨⟨⟨⟨hp7.1, hp1.1, H12⟩, hp1.1, hp11.1⟩, hp1.1⟩, ⟨⟨⟨⟨⟨hp2.1, hp3.1⟩, hp1.1, hp8.1⟩, hp1.1,
      H14⟩, hn2⟩, hp4.1, hn2⟩, ?_⟩
  have hx1 : e ^ k1 ≠ 0 := (zpow_ne_zero k1 H2)
  have hx2 : x ^ k1 ≠ 0 := (zpow_ne_zero k1 (L.pow.ne_zero _ _ H11))
  have hx3 : x ≠ 0 := (L.pow.ne_zero _ _ H11)
  have hx4 : c + d * x ^ k1 ≠ 0 := (L.pow.ne_zero _ _ H14)
  have hn3 : m + (k1 : 𝕜) * (p + q) + 1 ≠ 0 := fun h => hn1 (by linear_combination h)
  generalize P.pow (e * x) m = X1 at *
  generalize x ^ k1 = X2 at *
  generalize e ^ k1 = X3 at *
  generalize P.pow (a + b * X2) p = X4 at *
  generalize P.pow (c + d * X2) q = X5 at *
  generalize eD1 : c + d * X2 = D1 at *
  generalize eD2 : m + (k1 : 𝕜) * (p + q) + 1 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rule38_nondegenerate_v2fractional_real :
    CRule.HoldsFX rule38_nondegenerate.heads rule38_nondegenerate .real :=
  ⟨by simp [Supported, rule38_nondegenerate.heads, rule38.heads], fun E _ =>
    rule38_nondegenerate_reduction (Laws.realWith E)⟩

theorem rule38_nondegenerate_v2fractional_complex :
    CRule.HoldsFX rule38_nondegenerate.heads rule38_nondegenerate .complex :=
  ⟨by simp [Supported, rule38_nondegenerate.heads, rule38.heads], fun E _ =>
    rule38_nondegenerate_reduction (Laws.complexWith E)⟩

theorem rule40_reduction [CharZero 𝕜] (L : Laws I P) (O : OrderLaws I) :
    AntiderivRecHoldsF I P "x" rule40.conditions rule40.body rule40.result rule40.integrals := by
  refine L.reduction (derivative% rule40) rfl (by decide) fun env hc x hF => ?_
  simp only [rule40, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, Smooth] at hc hF ⊢
  generalize env "e" = e, env "m" = m, env "a" = a, env "b" = b, env "n" = n, env "p" = p,
      env "c" = c, env "d" = d, env "q" = q at *
  obtain ⟨H1, ⟨k1, rfl⟩, Hg1, Ho1, H2, H3, H4, H5, H6, H7, H8⟩ := hc
  obtain ⟨⟨H9, H10, H11⟩, H12, H13⟩ := hF
  have hp1 := L.int_pow (v := x) (e := (k1 : 𝕜)) (r := x ^ k1) k1 (L.pow.ne_zero _ _ H12)
      (by ring) (rfl)
  have hp2 := L.shift (v := e * x) (e := m + 1) (r := P.pow (e * x) m * (e * x)) 1 1 H9 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp3 := L.int_pow (v := e) (e := (k1 : 𝕜)) (r := e ^ k1) k1 (H2)
      (by ring) (rfl)
  have hp4 := L.shift (v := e * x) (e := m + 1 + -1) (r := P.pow (e * x) m) 1 0 H9 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hz1 : x ^ (k1 - 1) = x ^ k1
      * x⁻¹ := zpow_shift (n := k1) (L.pow.ne_zero _ _ H10) 1 (-1) (by ring)
          (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp5 := L.int_pow (v := x) (e := (k1 : 𝕜) + -1) (r := x ^ k1
      * x⁻¹) (k1 - 1) ((L.pow.ne_zero _ _ H10))
      (by push_cast; ring) (hz1)
  have hb1 : (e * x) ^ k1 = e ^ k1 * x ^ k1 := by
    rw [show e * x = e * x by ring, mul_zpow]
  have hp6 := L.shift (v := e * x) (e := m + (k1 : 𝕜)) (r := P.pow (e * x) m * (e ^ k1
      * x ^ k1)) 1 k1 H9 rfl
      (by push_cast; ring) (by rw [hb1]; simp only [zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, hp6.2] at H11 H13 ⊢
  have hp7 := L.shift (v := a + b * x ^ k1) (e := p + 1) (r := P.pow (a + b * x ^ k1) p * (a + b
      * x ^ k1)) 1 1 H11 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp8 := L.shift (v := c + d * x ^ k1) (e := q + 1) (r := P.pow (c + d * x ^ k1) q * (c + d
      * x ^ k1)) 1 1 H13 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp9 := L.shift (v := a + b * x ^ k1) (e := p + 1 + -1) (r := P.pow (a + b
      * x ^ k1) p) 1 0 H11 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp10 := L.shift (v := c + d * x ^ k1) (e := q + 1 + -1) (r := P.pow (c + d
      * x ^ k1) q) 1 0 H13 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  simp only [hp7.2, hp8.2, hp9.2, hp10.2]
  have hn1 : m + 1 ≠ 0 := fun h => O.combination _ _ _ _ 1 0 0 (by decide) Ho1 Ho1
      (by push_cast; linear_combination -h)
  have hn2 : a * c * e * (m + 1) ≠ 0 := by
    rw [show a * c * e * (m + 1) = a * c * e * (m + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (H3) (H6)) (H2)) (hn1)
  have hn3 : a * c * e ^ k1 * (m + 1) ≠ 0 := by
    rw [show a * c * e ^ k1 * (m + 1) = e ^ k1 * a * c * (m + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero ((zpow_ne_zero k1 H2)) (H3)) (H6)) (hn1)
  refine ⟨⟨⟨⟨hp6.1, hp1.1, H11⟩, hp1.1, H13⟩, hp1.1⟩, ⟨⟨⟨⟨hp2.1, hp1.1, hp7.1⟩, hp1.1, hp8.1⟩,
      hn2⟩, hp3.1, hn3⟩, ?_⟩
  have hx1 : e ^ k1 ≠ 0 := (zpow_ne_zero k1 H2)
  have hx2 : x ≠ 0 := (L.pow.ne_zero _ _ H10)
  have hn4 : m + 1 ≠ 0 := fun h => hn1 (by linear_combination h)
  generalize P.pow (e * x) m = X1 at *
  generalize x ^ k1 = X2 at *
  generalize e ^ k1 = X3 at *
  generalize P.pow (a + b * X2) p = X4 at *
  generalize P.pow (c + d * X2) q = X5 at *
  generalize eD1 : m + 1 = D1 at *
  field_simp
  subst eD1
  ring

theorem rule40_v2fractional_real : CRule.HoldsFX rule40.heads rule40 .real :=
  ⟨by simp [Supported, rule40.heads], fun E _ =>
    rule40_reduction (Laws.realWith E) (.realWith E)⟩

theorem rule40_v2fractional_complex : CRule.HoldsFX rule40.heads rule40 .complex :=
  ⟨by simp [Supported, rule40.heads], fun E _ =>
    rule40_reduction (Laws.complexWith E) (.complexWith E)⟩

end

end OSR.Rubi.S1_1_3_4

/-! ### Corrected rules that are linear combinations of integrals -/

namespace OSR.Rubi.S1_1_3_4

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit OSR.Rubi.Stated.Common
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

/-- The first integral has (a + b x^n)^p for the list's (a + b x^n)^(p - 1). -/
def rule45_corrected : CRule where
  id := "integration.rubi_1_1_3_4_r48_corrected"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.4 (e x)^m (a+b x^n)^p (c+d x^n)^q:48"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.var "x") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.var "p"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.var "b") (.pow (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.pow (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.var "x") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.var "p")))),
    ("I2", (.app2 .mul (.app2 .mul (.var "x") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .add (.var "p") (.int 1)))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))) (.int (-1)))))]
  independent := ["a", "b", "n", "p", "c", "d"]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0)]
  priority := 201235
  description := "RUBI 1.1.3.4 #48"
  provenance := migrated "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.4 (e x)^m (a+b x^n)^p (c+d x^n)^q:48" "1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.4 (e x)^m (a+b x^n)^p (c+d x^n)^q.m#48"

theorem rule45_corrected_linear [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule45_corrected.conditions rule45_corrected.body
      rule45_corrected.result rule45_corrected.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule45_corrected, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "n" = n, env "p" = p, env "c" = c, env "d" = d at *
  obtain ⟨⟨hx, hp⟩, hx', hD⟩ := hF
  have hq := L.shift 1 1 hp rfl (e := p + 1) (by push_cast; ring) rfl
  have hB := L.pow.ne_zero _ _ hp
  refine ⟨⟨⟨hx, hp⟩, ⟨hx, hq.1⟩, hx, hD⟩, ⟨hc, hc⟩, ?_⟩
  rw [hq.2, zpow_one, zpow_one]
  linear_combination (x * P.pow (a + b * P.pow x n) p) * ((c + d * P.pow x n)⁻¹ * mul_inv_cancel₀ hc -
    b * (b * c + -1 * a * d)⁻¹ * mul_inv_cancel₀ hD)

theorem rule45_corrected_fractional_real : rule45_corrected.HoldsF .real := rule45_corrected_linear Laws.real

theorem rule45_corrected_fractional_complex : rule45_corrected.HoldsF .complex := rule45_corrected_linear Laws.complex

end

end OSR.Rubi.S1_1_3_4
