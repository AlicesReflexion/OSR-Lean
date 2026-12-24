module

public import OSR.Calculus
public import OSR.Expr
public import OSR.Registry
public import OSR.Rubi.C1.S1_1_3_4.Stated2
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.ReductionFormula
public import OSR.Toolkit.RootSubstitution
public import OSR.Toolkit.LawsWithHeads

@[expose] public section
noncomputable section

/-! # Rubi section 1.1.3.4: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S1_1_3_4

/-! Rules whose substitution is `y = u ^ (1/k)`, `k` the denominator of an exponent. -/

section

open OSR OSR.Calculus OSR.FractionalPower

theorem rule60_substF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (K : PowerCalc I P)
    (A : PowerAlg I P) (L : PowerRoot P) (D : ReadsDenominator I) :
    AntiderivSubstHoldsF I P rule60.x rule60.conditions rule60.body rule60.result
      rule60.integrals rule60.substs :=
  antiderivSubstHoldsF_root K A D (.inl ⟨rfl, rfl⟩) (by decide) (fun _ hc => (hc _
  (List.mem_of_getElem? (i := 1) rfl)).2)
    fun env hc q v y w r => .mul_right (.mul_right (.root_any K L r) (.pow (.app2 _ (.var rfl)
    (.app2 _ (.var rfl) (.root_pow K r))) (.var rfl) (by decide))) (.pow (.app2 _ (.var rfl) (.app2
    _ (.var rfl) (.root_pow K r))) (.var rfl) (by decide))

theorem rule60_v2fractional_real : CRule.HoldsFX rule60.heads rule60 .real :=
  ⟨by simp [Supported, rule60.heads, Heads.denominator], fun E hE => rule60_substF (PowerCalc.realWith E)
    (Toolkit.PowerAlg.realWith E) (PowerRoot.realWith E)
    (hE Heads.denominator (by simp [rule60.heads]) _ rfl)⟩

theorem rule60_v2fractional_complex : CRule.HoldsFX rule60.heads rule60 .complex :=
  ⟨by simp [Supported, rule60.heads, Heads.denominator], fun E hE => rule60_substF (PowerCalc.complexWith E)
    (Toolkit.PowerAlg.complexWith E) (PowerRoot.complexWith E)
    (hE Heads.denominator (by simp [rule60.heads]) _ rfl)⟩

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule65_reduction [CharZero 𝕜] (L : Laws I P) (O : OrderLaws I) :
    AntiderivRecHoldsF I P "x" rule65.conditions rule65.body rule65.result rule65.integrals := by
  refine L.reduction (derivative% rule65) rfl (by decide) fun env hc x hF => ?_
  simp only [rule65, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, Smooth] at hc hF ⊢
  generalize env "e" = e, env "m" = m, env "a" = a, env "b" = b, env "n" = n, env "p" = p,
      env "c" = c, env "d" = d, env "q" = q at *
  obtain ⟨H1, Ho1, Ho2, H2, H3, H4, H5, H6, H7, H8⟩ := hc
  obtain ⟨⟨H9, H10, H11⟩, H12, H13⟩ := hF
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
  have hp5 := L.shift (v := c + d * P.pow x n) (e := q + -1 * 1) (r := P.pow (c + d
      * P.pow x n) q * (c + d * P.pow x n)⁻¹) 1 (-1) H13 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp6 := L.shift (v := a + b * P.pow x n) (e := p + 1 + -1) (r := P.pow (a + b
      * P.pow x n) p) 1 0 H11 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp7 := L.shift (v := c + d * P.pow x n) (e := q + -1 * 1 + -1) (r := P.pow (c + d
      * P.pow x n) q * ((c + d * P.pow x n) ^ 2)⁻¹) 1 (-2) H13 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp8 := L.shift (v := c + d * P.pow x n) (e := q + -1 * 2) (r := P.pow (c + d
      * P.pow x n) q * ((c + d * P.pow x n) ^ 2)⁻¹) 1 (-2) H13 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp4.2, hp5.2, hp6.2, hp7.2, hp8.2]
  have hn1 : p + 1 ≠ 0 := fun h => O.combination _ _ _ _ 1 0 0 (by decide) Ho1 Ho1
      (by push_cast; linear_combination -h)
  have hn2 : a * b * e * n * (p + 1) ≠ 0 := by
    rw [show a * b * e * n * (p + 1) = a * b * e * n * (p + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (H4) (H5)) (H2)) (H6)) (hn1)
  have hn3 : a * b * n * (p + 1) ≠ 0 := by
    rw [show a * b * n * (p + 1) = a * b * n * (p + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (H4) (H5)) (H6)) (hn1)
  refine ⟨⟨⟨⟨H9, H10, hp4.1⟩, H10, hp8.1⟩, H10⟩, ⟨⟨⟨⟨hp1.1, H10, hp4.1⟩, H10, hp5.1⟩, hn2⟩, hn3⟩,
      ?_⟩
  have hx1 : x ≠ 0 := (L.pow.ne_zero _ _ H10)
  have hx2 : c + d * P.pow x n ≠ 0 := (L.pow.ne_zero _ _ H13)
  have hn4 : p + 1 ≠ 0 := fun h => hn1 (by linear_combination h)
  generalize P.pow (e * x) m = X1 at *
  generalize P.pow x n = X2 at *
  generalize P.pow (a + b * X2) p = X3 at *
  generalize P.pow (c + d * X2) q = X4 at *
  generalize eD1 : c + d * X2 = D1 at *
  generalize eD2 : p + 1 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rule65_v2fractional_real : CRule.HoldsFX rule65.heads rule65 .real :=
  ⟨by simp [Supported, rule65.heads], fun E _ =>
    rule65_reduction (Laws.realWith E) (.realWith E)⟩

theorem rule65_v2fractional_complex : CRule.HoldsFX rule65.heads rule65 .complex :=
  ⟨by simp [Supported, rule65.heads], fun E _ =>
    rule65_reduction (Laws.complexWith E) (.complexWith E)⟩

theorem rule66_reduction [CharZero 𝕜] (L : Laws I P) (O : OrderLaws I) :
    AntiderivRecHoldsF I P "x" rule66.conditions rule66.body rule66.result rule66.integrals := by
  refine L.reduction (derivative% rule66) rfl (by decide) fun env hc x hF => ?_
  simp only [rule66, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_zero,
    Smooth] at hc hF ⊢
  generalize env "e" = e, env "m" = m, env "a" = a, env "b" = b, env "n" = n, env "p" = p,
      env "c" = c, env "d" = d, env "q" = q at *
  obtain ⟨H1, Ho1, Hg1, Ho2, H2, H3, H4, H5, H6, H7, H8, H9⟩ := hc
  obtain ⟨⟨H10, H11, H12⟩, H13, H14⟩ := hF
  have hp1 := L.shift (v := e * x) (e := m + 1) (r := P.pow (e * x) m * (e * x)) 1 1 H10 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp2 := L.shift (v := e * x) (e := m + 1 + -1) (r := P.pow (e * x) m) 1 0 H10 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp3 := L.shift (v := x) (e := n + -1) (r := P.pow x n * x⁻¹) 1 (-1) H11 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2, hp3.2]
  have hp4 := L.shift (v := a + b * P.pow x n) (e := p + 1) (r := P.pow (a + b * P.pow x n) p
      * (a + b * P.pow x n)) 1 1 H12 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp5 := L.shift (v := a + b * P.pow x n) (e := p + 1 + -1) (r := P.pow (a + b
      * P.pow x n) p) 1 0 H12 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp6 := L.shift (v := c + d * P.pow x n) (e := q + -1) (r := P.pow (c + d * P.pow x n) q
      * (c + d * P.pow x n)⁻¹) 1 (-1) H14 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp7 := L.shift (v := c + d * P.pow x n) (e := q + -1 * 1) (r := P.pow (c + d
      * P.pow x n) q * (c + d * P.pow x n)⁻¹) 1 (-1) H14 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp4.2, hp5.2, hp6.2, hp7.2]
  have hn1 : p + 1 ≠ 0 := fun h => O.combination _ _ _ _ 1 0 0 (by decide) Ho1 Ho1
      (by push_cast; linear_combination -h)
  have hn2 : a * e * n * (p + 1) ≠ 0 := by
    rw [show a * e * n * (p + 1) = a * e * n * (p + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (H4) (H2)) (H6)) (hn1)
  have hn3 : a * n * (p + 1) ≠ 0 := by
    rw [show a * n * (p + 1) = a * n * (p + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (H4) (H6)) (hn1)
  refine ⟨⟨⟨⟨H10, H11, hp4.1⟩, H11, hp7.1⟩, H11⟩, ⟨⟨⟨⟨hp1.1, H11, hp4.1⟩, H11, H14⟩, hn2⟩, hn3⟩, ?_⟩
  have hx1 : x ≠ 0 := (L.pow.ne_zero _ _ H11)
  have hx2 : c + d * P.pow x n ≠ 0 := (L.pow.ne_zero _ _ H14)
  have hn4 : p + 1 ≠ 0 := fun h => hn1 (by linear_combination h)
  generalize P.pow (e * x) m = X1 at *
  generalize P.pow x n = X2 at *
  generalize P.pow (a + b * X2) p = X3 at *
  generalize P.pow (c + d * X2) q = X4 at *
  generalize eD1 : c + d * X2 = D1 at *
  generalize eD2 : p + 1 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rule66_v2fractional_real : CRule.HoldsFX rule66.heads rule66 .real :=
  ⟨by simp [Supported, rule66.heads], fun E _ =>
    rule66_reduction (Laws.realWith E) (.realWith E)⟩

theorem rule66_v2fractional_complex : CRule.HoldsFX rule66.heads rule66 .complex :=
  ⟨by simp [Supported, rule66.heads], fun E _ =>
    rule66_reduction (Laws.complexWith E) (.complexWith E)⟩

theorem rule67_reduction [CharZero 𝕜] (L : Laws I P) (O : OrderLaws I) :
    AntiderivRecHoldsF I P "x" rule67.conditions rule67.body rule67.result rule67.integrals := by
  refine L.reduction (derivative% rule67) rfl (by decide) fun env hc x hF => ?_
  simp only [rule67, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, Smooth] at hc hF ⊢
  generalize env "e" = e, env "m" = m, env "a" = a, env "b" = b, env "n" = n, env "p" = p,
      env "c" = c, env "d" = d, env "q" = q at *
  obtain ⟨H1, Ho1, H2, H3, H4, H5, H6, H7, H8, H9⟩ := hc
  obtain ⟨⟨H10, H11, H12⟩, H13, H14⟩ := hF
  have hp1 := L.shift (v := e * x) (e := m + 1) (r := P.pow (e * x) m * (e * x)) 1 1 H10 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp2 := L.shift (v := e * x) (e := m + 1 + -1) (r := P.pow (e * x) m) 1 0 H10 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp3 := L.shift (v := x) (e := n + -1) (r := P.pow x n * x⁻¹) 1 (-1) H11 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2, hp3.2]
  have hp4 := L.shift (v := a + b * P.pow x n) (e := p + 1) (r := P.pow (a + b * P.pow x n) p
      * (a + b * P.pow x n)) 1 1 H12 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp5 := L.shift (v := c + d * P.pow x n) (e := q + 1) (r := P.pow (c + d * P.pow x n) q
      * (c + d * P.pow x n)) 1 1 H14 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp6 := L.shift (v := a + b * P.pow x n) (e := p + 1 + -1) (r := P.pow (a + b
      * P.pow x n) p) 1 0 H12 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp7 := L.shift (v := c + d * P.pow x n) (e := q + 1 + -1) (r := P.pow (c + d
      * P.pow x n) q) 1 0 H14 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  simp only [hp4.2, hp5.2, hp6.2, hp7.2]
  have hn1 : a * d - b * c ≠ 0 := fun h => H1 (by linear_combination -1 * h)
  have hn2 : p + 1 ≠ 0 := fun h => O.combination _ _ _ _ 1 0 0 (by decide) Ho1 Ho1
      (by push_cast; linear_combination -h)
  have hn3 : a * e * n * (b * c + -1 * a * d) * (p + 1) ≠ 0 := by
    rw [show a * e * n * (b * c + -1 * a * d) * (p + 1) = (-1) * (a * d - b * c) * a * e * n
        * (p + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (hn1))
        (H4)) (H2)) (H6)) (hn2)
  have hn4 : a * n * (b * c + -1 * a * d) * (p + 1) ≠ 0 := by
    rw [show a * n * (b * c + -1 * a * d) * (p + 1) = (-1) * (a * d - b * c) * a * n
        * (p + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (hn1)) (H4)) (H6)) (hn2)
  refine ⟨⟨⟨⟨H10, H11, hp4.1⟩, H11, H14⟩, H11⟩, ⟨⟨⟨⟨hp1.1, H11, hp4.1⟩, H11, hp5.1⟩, hn3⟩, hn4⟩, ?_⟩
  have hx1 : x ≠ 0 := (L.pow.ne_zero _ _ H11)
  have hn5 : p + 1 ≠ 0 := fun h => hn2 (by linear_combination h)
  generalize P.pow (e * x) m = X1 at *
  generalize P.pow x n = X2 at *
  generalize P.pow (a + b * X2) p = X3 at *
  generalize P.pow (c + d * X2) q = X4 at *
  generalize eD1 : b * c + -1 * a * d = D1 at *
  generalize eD2 : p + 1 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rule67_v2fractional_real : CRule.HoldsFX rule67.heads rule67 .real :=
  ⟨by simp [Supported, rule67.heads], fun E _ =>
    rule67_reduction (Laws.realWith E) (.realWith E)⟩

theorem rule67_v2fractional_complex : CRule.HoldsFX rule67.heads rule67 .complex :=
  ⟨by simp [Supported, rule67.heads], fun E _ =>
    rule67_reduction (Laws.complexWith E) (.complexWith E)⟩

/-- `rule68` where the denominators of the result are not zero. -/
def rule68_nondegenerate : CRule := {rule68 with
  id := rule68.id ++ "_nondegenerate"
  conditions := rule68.conditions ++ [.ne (.app2 .add (.app2 .add (.app2 .add (.var "m")
      (.app2 .mul (.var "n") (.var "p"))) (.app2 .mul (.var "n") (.var "q"))) (.int 1)) (.int 0)]}

/-- The heads `rule68_nondegenerate` uses, with their registered meanings. -/
noncomputable def rule68_nondegenerate.heads : List HeadSem := rule68.heads

theorem rule68_nondegenerate_reduction [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule68_nondegenerate.conditions rule68_nondegenerate.body
        rule68_nondegenerate.result rule68_nondegenerate.integrals := by
  refine L.reduction (derivative% rule68_nondegenerate) rfl (by decide) fun env hc x hF => ?_
  simp only [rule68_nondegenerate, rule68, List.cons_append, List.nil_append, Conds, CondVal, Doms,
    Dom, val, withHoles, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and, and_true,
    Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_zero,
    Smooth] at hc hF ⊢
  generalize env "e" = e, env "m" = m, env "a" = a, env "b" = b, env "n" = n, env "p" = p,
      env "c" = c, env "d" = d, env "q" = q at *
  obtain ⟨H1, Hg1, Hg2, H2, H3, H4, H5, H6, H7, H8, H9⟩ := hc
  obtain ⟨⟨H10, H11, H12⟩, H13, H14⟩ := hF
  have hp1 := L.shift (v := e * x) (e := m + 1) (r := P.pow (e * x) m * (e * x)) 1 1 H10 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp2 := L.shift (v := e * x) (e := m + 1 + -1) (r := P.pow (e * x) m) 1 0 H10 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp3 := L.shift (v := x) (e := n + -1) (r := P.pow x n * x⁻¹) 1 (-1) H11 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2, hp3.2]
  have hp4 := L.shift (v := a + b * P.pow x n) (e := p + -1) (r := P.pow (a + b * P.pow x n) p
      * (a + b * P.pow x n)⁻¹) 1 (-1) H12 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp5 := L.shift (v := c + d * P.pow x n) (e := q + -1) (r := P.pow (c + d * P.pow x n) q
      * (c + d * P.pow x n)⁻¹) 1 (-1) H14 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp6 := L.shift (v := a + b * P.pow x n) (e := p + -1 * 1) (r := P.pow (a + b
      * P.pow x n) p * (a + b * P.pow x n)⁻¹) 1 (-1) H12 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp7 := L.shift (v := c + d * P.pow x n) (e := q + -1 * 1) (r := P.pow (c + d
      * P.pow x n) q * (c + d * P.pow x n)⁻¹) 1 (-1) H14 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp4.2, hp5.2, hp6.2, hp7.2]
  have hn1 : e * (m + n * (p + q) + 1) ≠ 0 := by
    rw [show e * (m + n * (p + q) + 1) = e * (m + n * p + n * q + 1) by ring]
    exact mul_ne_zero (H2) (H9)
  have hn2 : m + n * (p + q) + 1 ≠ 0 := fun h => H9 (by linear_combination h)
  refine ⟨⟨⟨⟨H10, H11, hp6.1⟩, H11, hp7.1⟩, H11⟩, ⟨⟨⟨⟨hp1.1, H11, H12⟩, H11, H14⟩, hn1⟩, hn2⟩, ?_⟩
  have hx1 : x ≠ 0 := (L.pow.ne_zero _ _ H11)
  have hx2 : a + b * P.pow x n ≠ 0 := (L.pow.ne_zero _ _ H12)
  have hx3 : c + d * P.pow x n ≠ 0 := (L.pow.ne_zero _ _ H14)
  generalize P.pow (e * x) m = X1 at *
  generalize P.pow x n = X2 at *
  generalize P.pow (a + b * X2) p = X3 at *
  generalize P.pow (c + d * X2) q = X4 at *
  generalize eD1 : a + b * X2 = D1 at *
  generalize eD2 : c + d * X2 = D2 at *
  generalize eD3 : m + n * (p + q) + 1 = D3 at *
  field_simp
  subst eD1 eD2 eD3
  ring

theorem rule68_nondegenerate_v2fractional_real :
    CRule.HoldsFX rule68_nondegenerate.heads rule68_nondegenerate .real :=
  ⟨by simp [Supported, rule68_nondegenerate.heads, rule68.heads], fun E _ =>
    rule68_nondegenerate_reduction (Laws.realWith E)⟩

theorem rule68_nondegenerate_v2fractional_complex :
    CRule.HoldsFX rule68_nondegenerate.heads rule68_nondegenerate .complex :=
  ⟨by simp [Supported, rule68_nondegenerate.heads, rule68.heads], fun E _ =>
    rule68_nondegenerate_reduction (Laws.complexWith E)⟩

/-- `rule69` where the denominators of the result are not zero. -/
def rule69_nondegenerate : CRule := {rule69 with
  id := rule69.id ++ "_nondegenerate"
  conditions := rule69.conditions ++ [.ne (.app2 .add (.app2 .add (.app2 .add (.var "m")
      (.app2 .mul (.var "n") (.var "p"))) (.app2 .mul (.var "n") (.var "q"))) (.int 1)) (.int 0)]}

/-- The heads `rule69_nondegenerate` uses, with their registered meanings. -/
noncomputable def rule69_nondegenerate.heads : List HeadSem := rule69.heads

theorem rule69_nondegenerate_reduction [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule69_nondegenerate.conditions rule69_nondegenerate.body
        rule69_nondegenerate.result rule69_nondegenerate.integrals := by
  refine L.reduction (derivative% rule69_nondegenerate) rfl (by decide) fun env hc x hF => ?_
  simp only [rule69_nondegenerate, rule69, List.cons_append, List.nil_append, Conds, CondVal, Doms,
    Dom, val, withHoles, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and, and_true,
    Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, Smooth] at hc hF ⊢
  generalize env "e" = e, env "m" = m, env "a" = a, env "b" = b, env "n" = n, env "p" = p,
      env "c" = c, env "d" = d, env "q" = q at *
  obtain ⟨H1, Ho1, H2, H3, H4, H5, H6, H7, H8, H9, H10⟩ := hc
  obtain ⟨⟨H11, H12, H13⟩, H14, H15⟩ := hF
  have hp1 := L.shift (v := e * x) (e := m + 1) (r := P.pow (e * x) m * (e * x)) 1 1 H11 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp2 := L.shift (v := e * x) (e := m + 1 + -1) (r := P.pow (e * x) m) 1 0 H11 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp3 := L.shift (v := x) (e := n + -1) (r := P.pow x n * x⁻¹) 1 (-1) H12 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2, hp3.2]
  have hp4 := L.shift (v := a + b * P.pow x n) (e := p + 1) (r := P.pow (a + b * P.pow x n) p
      * (a + b * P.pow x n)) 1 1 H13 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp5 := L.shift (v := c + d * P.pow x n) (e := q + -1 * 1) (r := P.pow (c + d
      * P.pow x n) q * (c + d * P.pow x n)⁻¹) 1 (-1) H15 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp6 := L.shift (v := a + b * P.pow x n) (e := p + 1 + -1) (r := P.pow (a + b
      * P.pow x n) p) 1 0 H13 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp7 := L.shift (v := c + d * P.pow x n) (e := q + -1 * 1 + -1) (r := P.pow (c + d
      * P.pow x n) q * ((c + d * P.pow x n) ^ 2)⁻¹) 1 (-2) H15 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp8 := L.shift (v := c + d * P.pow x n) (e := q + -1 * 2) (r := P.pow (c + d
      * P.pow x n) q * ((c + d * P.pow x n) ^ 2)⁻¹) 1 (-2) H15 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp4.2, hp5.2, hp6.2, hp7.2, hp8.2]
  have hn1 : b * e * (m + n * (p + q) + 1) ≠ 0 := by
    rw [show b * e * (m + n * (p + q) + 1) = b * e * (m + n * p + n * q + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (H5) (H2)) (H10)
  have hn2 : b * (m + n * (p + q) + 1) ≠ 0 := by
    rw [show b * (m + n * (p + q) + 1) = b * (m + n * p + n * q + 1) by ring]
    exact mul_ne_zero (H5) (H10)
  refine ⟨⟨⟨⟨H11, H12, H13⟩, H12, hp8.1⟩, H12⟩, ⟨⟨⟨⟨hp1.1, H12, hp4.1⟩, H12, hp5.1⟩, hn1⟩, hn2⟩, ?_⟩
  have hx1 : x ≠ 0 := (L.pow.ne_zero _ _ H12)
  have hx2 : c + d * P.pow x n ≠ 0 := (L.pow.ne_zero _ _ H15)
  have hn3 : m + n * (p + q) + 1 ≠ 0 := fun h => H10 (by linear_combination h)
  generalize P.pow (e * x) m = X1 at *
  generalize P.pow x n = X2 at *
  generalize P.pow (a + b * X2) p = X3 at *
  generalize P.pow (c + d * X2) q = X4 at *
  generalize eD1 : c + d * X2 = D1 at *
  generalize eD2 : m + n * (p + q) + 1 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rule69_nondegenerate_v2fractional_real :
    CRule.HoldsFX rule69_nondegenerate.heads rule69_nondegenerate .real :=
  ⟨by simp [Supported, rule69_nondegenerate.heads, rule69.heads], fun E _ =>
    rule69_nondegenerate_reduction (Laws.realWith E)⟩

theorem rule69_nondegenerate_v2fractional_complex :
    CRule.HoldsFX rule69_nondegenerate.heads rule69_nondegenerate .complex :=
  ⟨by simp [Supported, rule69_nondegenerate.heads, rule69.heads], fun E _ =>
    rule69_nondegenerate_reduction (Laws.complexWith E)⟩

end

end OSR.Rubi.S1_1_3_4
