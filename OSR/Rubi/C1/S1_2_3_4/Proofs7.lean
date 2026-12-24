module

public import OSR.Toolkit.LinearCombinationRoots
public import OSR.Rubi.Stated.Common
public import OSR.Toolkit.LinearCombination
public import OSR.Calculus
public import OSR.Expr
public import OSR.Registry
public import OSR.Rubi.C1.S1_2_3_4.Stated2
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.PowerSuccSubstitution
public import OSR.Toolkit.ReductionFormula
public import OSR.Toolkit.RootSubstitution
public import OSR.Toolkit.RootLeaves
public import OSR.Toolkit.LawsWithHeads

@[expose] public section
noncomputable section

/-! # Rubi section 1.2.3.4: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S1_2_3_4

/-! Rules whose substitution is `y = x ^ (m + 1)`. -/

section

open OSR OSR.Calculus OSR.FractionalPower

theorem rule85_substF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (K : PowerCalc I P)
    (A : PowerAlg I P) : AntiderivSubstHoldsF I P rule85.x rule85.conditions rule85.body rule85.result
      rule85.integrals rule85.substs :=
  antiderivSubstHoldsF_power_succ K A "m" (by decide) (fun _ hc => (K.int_over_succ (hc _
  (List.mem_of_getElem? (i := 3) rfl))).1)
    fun env hc v hv => .mul_right (.factor_mul (fun _ => eval_power_self) (.pow (.app2 _ (.var rfl)
    (.app2 _ (.var rfl) (.power_over K A hv (K.int_over_succ (hc _ (List.mem_of_getElem? (i := 3)
    rfl))) trivial rfl))) (.var rfl) (by decide))) (.pow (.app2 _ (.app2 _ (.var rfl) (.app2 _
    (.var rfl) (.power_over K A hv (K.int_over_succ (hc _ (List.mem_of_getElem? (i := 3) rfl)))
    trivial rfl))) (.app2 _ (.var rfl) (.power_over K A hv (K.succ_two (K.int_over_succ (hc _
    (List.mem_of_getElem? (i := 3) rfl))) (hc _ (List.mem_of_getElem? (i := 0) rfl))) ⟨trivial,
    trivial⟩ (K.eval_two (hc _ (List.mem_of_getElem? (i := 0) rfl)))))) (.var rfl) (by decide))

theorem rule85_v2fractional_real : CRule.HoldsFX rule85.heads rule85 .real :=
  ⟨by simp [Supported, rule85.heads], fun E _ =>
    rule85_substF (PowerCalc.realWith E) (Toolkit.PowerAlg.realWith E)⟩

theorem rule85_v2fractional_complex : CRule.HoldsFX rule85.heads rule85 .complex :=
  ⟨by simp [Supported, rule85.heads], fun E _ =>
    rule85_substF (PowerCalc.complexWith E) (Toolkit.PowerAlg.complexWith E)⟩

theorem rule86_substF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (K : PowerCalc I P)
    (A : PowerAlg I P) : AntiderivSubstHoldsF I P rule86.x rule86.conditions rule86.body rule86.result
      rule86.integrals rule86.substs :=
  antiderivSubstHoldsF_power_succ K A "m" (by decide) (fun _ hc => (K.int_over_succ (hc _
  (List.mem_of_getElem? (i := 2) rfl))).1)
    fun env hc v hv => .mul_right (.factor_mul (fun _ => eval_power_self) (.pow (.app2 _ (.var rfl)
    (.app2 _ (.var rfl) (.power_over K A hv (K.int_over_succ (hc _ (List.mem_of_getElem? (i := 2)
    rfl))) trivial rfl))) (.var rfl) (by decide))) (.pow (.app2 _ (.var rfl) (.app2 _ (.var rfl)
    (.power_over K A hv (K.succ_two (K.int_over_succ (hc _ (List.mem_of_getElem? (i := 2) rfl)))
    (hc _ (List.mem_of_getElem? (i := 0) rfl))) ⟨trivial, trivial⟩ (K.eval_two (hc _
    (List.mem_of_getElem? (i := 0) rfl)))))) (.var rfl) (by decide))

theorem rule86_v2fractional_real : CRule.HoldsFX rule86.heads rule86 .real :=
  ⟨by simp [Supported, rule86.heads], fun E _ =>
    rule86_substF (PowerCalc.realWith E) (Toolkit.PowerAlg.realWith E)⟩

theorem rule86_v2fractional_complex : CRule.HoldsFX rule86.heads rule86 .complex :=
  ⟨by simp [Supported, rule86.heads], fun E _ =>
    rule86_substF (PowerCalc.complexWith E) (Toolkit.PowerAlg.complexWith E)⟩

end

/-! Rules whose substitution is `y = u ^ (1/k)`, `k` the denominator of an exponent. -/

section

open OSR OSR.Calculus OSR.FractionalPower

theorem rule81_substF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (K : PowerCalc I P)
    (A : PowerAlg I P) (L : PowerRoot P) (D : ReadsDenominator I) :
    AntiderivSubstHoldsF I P rule81.x rule81.conditions rule81.body rule81.result
      rule81.integrals rule81.substs :=
  antiderivSubstHoldsF_root K A D (.inl ⟨rfl, rfl⟩) (by decide) (fun _ hc => (hc _
  (List.mem_of_getElem? (i := 2) rfl)).2)
    fun env hc q v y w r => .mul_right (.mul_right (.root_any K L r) (.pow (.app2 _ (.var rfl)
    (.app2 _ (.var rfl) (.root_pow K r))) (.var rfl) (by decide))) (.pow (.app2 _ (.app2 _ (.var
    rfl) (.app2 _ (.var rfl) (.root_pow K r))) (.app2 _ (.var rfl) (.root_any L r (r.times_two (hc
    _ (List.mem_of_getElem? (i := 0) rfl)))))) (.var rfl) (by decide))

theorem rule81_v2fractional_real : CRule.HoldsFX rule81.heads rule81 .real :=
  ⟨by simp [Supported, rule81.heads, Heads.denominator], fun E hE => rule81_substF (PowerCalc.realWith E)
    (Toolkit.PowerAlg.realWith E) (PowerRoot.realWith E)
    (hE Heads.denominator (by simp [rule81.heads]) _ rfl)⟩

theorem rule81_v2fractional_complex : CRule.HoldsFX rule81.heads rule81 .complex :=
  ⟨by simp [Supported, rule81.heads, Heads.denominator], fun E hE => rule81_substF (PowerCalc.complexWith E)
    (Toolkit.PowerAlg.complexWith E) (PowerRoot.complexWith E)
    (hE Heads.denominator (by simp [rule81.heads]) _ rfl)⟩

theorem rule82_substF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (K : PowerCalc I P)
    (A : PowerAlg I P) (L : PowerRoot P) (D : ReadsDenominator I) :
    AntiderivSubstHoldsF I P rule82.x rule82.conditions rule82.body rule82.result
      rule82.integrals rule82.substs :=
  antiderivSubstHoldsF_root K A D (.inl ⟨rfl, rfl⟩) (by decide) (fun _ hc => (hc _
  (List.mem_of_getElem? (i := 1) rfl)).2)
    fun env hc q v y w r => .mul_right (.mul_right (.root_any K L r) (.pow (.app2 _ (.var rfl)
    (.app2 _ (.var rfl) (.root_pow K r))) (.var rfl) (by decide))) (.pow (.app2 _ (.var rfl) (.app2
    _ (.var rfl) (.root_any L r (r.times_two (hc _ (List.mem_of_getElem? (i := 0) rfl)))))) (.var
    rfl) (by decide))

theorem rule82_v2fractional_real : CRule.HoldsFX rule82.heads rule82 .real :=
  ⟨by simp [Supported, rule82.heads, Heads.denominator], fun E hE => rule82_substF (PowerCalc.realWith E)
    (Toolkit.PowerAlg.realWith E) (PowerRoot.realWith E)
    (hE Heads.denominator (by simp [rule82.heads]) _ rfl)⟩

theorem rule82_v2fractional_complex : CRule.HoldsFX rule82.heads rule82 .complex :=
  ⟨by simp [Supported, rule82.heads, Heads.denominator], fun E hE => rule82_substF (PowerCalc.complexWith E)
    (Toolkit.PowerAlg.complexWith E) (PowerRoot.complexWith E)
    (hE Heads.denominator (by simp [rule82.heads]) _ rfl)⟩

end

/-! Roots of a linear term -/

section

open OSR OSR.Calculus OSR.FractionalPower

theorem rule25_substF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (K : PowerCalc I P)
    (A : PowerAlg I P) (L : PowerRoot P) (D : ReadsDenominator I) :
    AntiderivSubstHoldsF I P rule25.x rule25.conditions rule25.body rule25.result
      rule25.integrals rule25.substs :=
  antiderivSubstHoldsF_root K A D (.inr (.inl ⟨"f", by decide, by decide, fun _ hc => ne_zero_of_ne
  (hc _ (List.mem_of_getElem? (i := 7) rfl)), rfl, rfl⟩)) (by decide) (fun _ hc => (hc _
  (List.mem_of_getElem? (i := 4) rfl)).2)
    fun env hc q v y w r => .mul_right (.mul_right (.root_pow K r) (.pow (.app2 _ (.var rfl)
    (.root_param K r (ne_zero_of_ne (hc _ (List.mem_of_getElem? (i := 7) rfl))) (hc _
    (List.mem_of_getElem? (i := 2) rfl)))) (.var rfl) (by decide))) (.pow (.app2 _ (.app2 _ (.var
    rfl) (.root_param K r (ne_zero_of_ne (hc _ (List.mem_of_getElem? (i := 7) rfl))) (hc _
    (List.mem_of_getElem? (i := 2) rfl)))) (.root_param_two K r (ne_zero_of_ne (hc _
    (List.mem_of_getElem? (i := 7) rfl))) (hc _ (List.mem_of_getElem? (i := 2) rfl)) (hc _
    (List.mem_of_getElem? (i := 0) rfl)))) (.var rfl) (by decide))

theorem rule25_v2fractional_real : CRule.HoldsFX rule25.heads rule25 .real :=
  ⟨by simp [Supported, rule25.heads, Heads.denominator], fun E hE => rule25_substF (PowerCalc.realWith E)
    (Toolkit.PowerAlg.realWith E) (PowerRoot.realWith E)
    (hE Heads.denominator (by simp [rule25.heads]) _ rfl)⟩

theorem rule25_v2fractional_complex : CRule.HoldsFX rule25.heads rule25 .complex :=
  ⟨by simp [Supported, rule25.heads, Heads.denominator], fun E hE => rule25_substF (PowerCalc.complexWith E)
    (Toolkit.PowerAlg.complexWith E) (PowerRoot.complexWith E)
    (hE Heads.denominator (by simp [rule25.heads]) _ rfl)⟩

end

end OSR.Rubi.S1_2_3_4

/-! ### Results that are linear combinations of integrals -/

namespace OSR.Rubi.S1_2_3_4

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit OSR.Rubi.Stated.Common
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule93_linear [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule93.conditions rule93.body rule93.result rule93.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule93, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, true_and, and_true,
    Bool.and_false, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    zpow_ofNat, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff] at hc hF ⊢
  generalize env "f" = f, env "m" = m, env "d" = d, env "e" = e, env "n" = n, env "q" = q,
      env "a" = a, env "b" = b, env "c" = c, env "n2" = n2, env "p" = p at *
  obtain ⟨rfl, H1, -, -, -, -, -, H2, H3, H4, H5, H6, H7, H8, H9, H10⟩ := hc
  obtain ⟨⟨H11, H12, H13⟩, ⟨H14, H15⟩, H16⟩ := hF
  exact ⟨⟨⟨H11, H12, H13⟩, ⟨H12, H15⟩, H16⟩, rfl⟩

theorem rule93_v2fractional_real : CRule.HoldsFX rule93.heads rule93 .real :=
  ⟨by simp [Supported, rule93.heads], fun E _ => rule93_linear (Laws.realWith E)⟩

theorem rule93_v2fractional_complex : CRule.HoldsFX rule93.heads rule93 .complex :=
  ⟨by simp [Supported, rule93.heads], fun E _ => rule93_linear (Laws.complexWith E)⟩

/-- Rubi 4.17.3.0 1.2.3.4 #89, with b^2 - 4 a c ≥ 0. -/
def rule89_nondegenerate : CRule where
  id := "integration.release4173_1_2_3_4_r89_nondegenerate"; legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.4 (f x)^m (d+e x^n)^q (a+b x^n+c x^(2 n))^p.m:89"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.var "n")))) (.var "q"))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .mul (.var "c") (.pow (.var "x") (.var "n2")))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.pow (.app2 .root (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 2)) (.int (-1)))) (.var "I1")) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.pow (.app2 .root (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 2)) (.int (-1)))) (.var "I2"))))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.var "n")))) (.var "q"))) (.pow (.app2 .add (.app2 .add (.var "b") (.app2 .mul (.int (-1)) (.app2 .root (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 2)))) (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.pow (.var "x") (.var "n")))) (.int (-1))))),
    ("I2", (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.var "n")))) (.var "q"))) (.pow (.app2 .add (.app2 .add (.var "b") (.app2 .root (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 2))) (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.pow (.var "x") (.var "n")))) (.int (-1)))))]
  independent := ["f", "m", "d", "e", "n", "q", "a", "b", "c", "n2"]
  conditions := [.eq (.var "n2") (.app2 .mul (.int 2) (.var "n")),
    .ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0),
    .nrat (.var "n"),
    .ne (.var "f") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "q") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ge (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0)]
  priority := 202898
  description := "Rubi 4.17.3.0 1.2.3.4 #89"
  provenance := release "1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.4 (f x)^m (d+e x^n)^q (a+b x^n+c x^(2 n))^p.m#89"

/-- The heads `rule89_nondegenerate` uses, with their registered meanings. -/
noncomputable def rule89_nondegenerate.heads : List OSR.HeadSem := rule89.heads

theorem rule89_nondegenerate_linear [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule89_nondegenerate.conditions rule89_nondegenerate.body rule89_nondegenerate.result rule89_nondegenerate.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule89_nondegenerate, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed,
    String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self,
    ite_true, ite_false, true_and, and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff] at hc hF ⊢
  generalize env "f" = f, env "m" = m, env "d" = d, env "e" = e, env "n" = n, env "q" = q,
      env "a" = a, env "b" = b, env "c" = c, env "n2" = n2 at *
  obtain ⟨rfl, H1, -, H2, H3, H4, H5, H6, H7, H8, H9, Hg1⟩ := hc
  obtain ⟨⟨H10, H11, H12⟩, ⟨H13, H14⟩, H15⟩ := hF
  have hp1 := L.shift (v := x) (e := 2 * n) (r := P.pow x n ^ 2) 2 0 H11 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, mul_one])
  simp only [hp1.2] at H15 ⊢
  have hn1 : P.pow x n ^ 2 * c + P.pow x n * b + a ≠ 0 := fun h => H15 (by linear_combination h)
  have hn2 : 4 * c * (P.pow x n ^ 2 * c + P.pow x n * b + a) ≠ 0 := by
    rw [show 4 * c * (P.pow x n ^ 2 * c + P.pow x n * b + a) = 4 * c * (P.pow x n ^ 2
        * c + P.pow x n * b + a) by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (H9)) (hn1)
  have hn3 : 2 * P.pow x n * c + b - I.root (b ^ 2 + -1 * 4 * a * c) 2 ≠ 0 := fun h => hn2 (by
    linear_combination (2 * P.pow x n * c + b + I.root (b ^ 2 + -1 * 4 * a * c) 2) * h + 1
        * L.root_sq _ (L.root_of_nonneg _ Hg1))
  have hn4 : b + -1 * I.root (b ^ 2 + -1 * 4 * a * c) 2 + 2 * c
      * P.pow x n ≠ 0 := fun h => hn3 (by linear_combination h)
  have hn5 : 2 * P.pow x n * c + b + I.root (b ^ 2 + -1 * 4 * a * c) 2 ≠ 0 := fun h => hn2 (by
    linear_combination (2 * P.pow x n * c + b - I.root (b ^ 2 + -1 * 4 * a * c) 2) * h + 1
        * L.root_sq _ (L.root_of_nonneg _ Hg1))
  have hn6 : b + I.root (b ^ 2 + -1 * 4 * a * c) 2 + 2 * c
      * P.pow x n ≠ 0 := fun h => hn5 (by linear_combination h)
  refine ⟨⟨⟨⟨H10, H11, H12⟩, ⟨(L.root_of_nonneg _ Hg1), H11⟩, hn4⟩, ⟨H10, H11, H12⟩,
      ⟨(L.root_of_nonneg _ Hg1), H11⟩, hn6⟩, ⟨⟨(L.root_of_nonneg _ Hg1),
      (L.root_ne (L.root_of_nonneg _ Hg1) H1)⟩, (L.root_of_nonneg _ Hg1),
      (L.root_ne (L.root_of_nonneg _ Hg1) H1)⟩, ?_⟩
  have hx1 : I.root (b ^ 2 + -1 * 4 * a * c) 2 ≠ 0 := (L.root_ne (L.root_of_nonneg _ Hg1) H1)
  have hs1 := L.root_sq _ (L.root_of_nonneg _ Hg1)
  generalize P.pow (f * x) m = X1 at *
  generalize P.pow x n = X2 at *
  generalize P.pow (d + e * X2) q = X3 at *
  generalize I.root (b ^ 2 + -1 * 4 * a * c) 2 = X4 at *
  have hd_hs1 : ((-1) * 4 * c) ≠ 0 := by simp only [ne_eq, mul_eq_zero, neg_eq_zero,
      OfNat.ofNat_ne_zero, one_ne_zero, not_false_eq_true, or_self, *]
  obtain rfl : a = (-b ^ 2 + X4 ^ 2) / ((-1) * 4
      * c) := (eq_div_iff hd_hs1).2 (by linear_combination -hs1)
  generalize eD1 : b + -1 * X4 + 2 * c * X2 = D1 at *
  generalize eD2 : b + X4 + 2 * c * X2 = D2 at *
  generalize eD3 : (-b ^ 2 + X4 ^ 2) / ((-1) * 4 * c) + b * X2 + c * X2 ^ 2 = D3 at *
  field_simp
  subst eD1 eD2 eD3
  field_simp
  ring

theorem rule89_nondegenerate_v2fractional_real : CRule.HoldsFX rule89_nondegenerate.heads rule89_nondegenerate .real :=
  ⟨by simp [Supported, rule89_nondegenerate.heads, rule89.heads],
      fun E _ => rule89_nondegenerate_linear (Laws.realWith E)⟩

theorem rule89_nondegenerate_v2fractional_complex : CRule.HoldsFX rule89_nondegenerate.heads rule89_nondegenerate .complex :=
  ⟨by simp [Supported, rule89_nondegenerate.heads, rule89.heads],
      fun E _ => rule89_nondegenerate_linear (Laws.complexWith E)⟩

/-- Rubi 4.17.3.0 1.2.3.4 #90, with -a c ≥ 0. -/
def rule90_nondegenerate : CRule where
  id := "integration.release4173_1_2_3_4_r90_nondegenerate"; legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.4 (f x)^m (d+e x^n)^q (a+b x^n+c x^(2 n))^p.m:90"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.var "n")))) (.var "q"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.var "n2")))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.pow (.app2 .mul (.int 2) (.app2 .root (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "c")) (.int 2))) (.int (-1)))) (.var "I1")) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.var "c") (.pow (.app2 .mul (.int 2) (.app2 .root (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "c")) (.int 2))) (.int (-1)))) (.var "I2"))))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.var "n")))) (.var "q"))) (.pow (.app2 .add (.app2 .root (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "c")) (.int 2)) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.pow (.var "x") (.var "n")))) (.int (-1))))),
    ("I2", (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.var "n")))) (.var "q"))) (.pow (.app2 .add (.app2 .root (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "c")) (.int 2)) (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))) (.int (-1)))))]
  independent := ["f", "m", "d", "e", "n", "q", "a", "c", "n2"]
  conditions := [.eq (.var "n2") (.app2 .mul (.int 2) (.var "n")),
    .nrat (.var "n"),
    .ne (.var "f") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "q") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "c") (.int 0),
    .ge (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "c")) (.int 0)]
  priority := 202899
  description := "Rubi 4.17.3.0 1.2.3.4 #90"
  provenance := release "1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.4 (f x)^m (d+e x^n)^q (a+b x^n+c x^(2 n))^p.m#90"

/-- The heads `rule90_nondegenerate` uses, with their registered meanings. -/
noncomputable def rule90_nondegenerate.heads : List OSR.HeadSem := rule90.heads

theorem rule90_nondegenerate_linear [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule90_nondegenerate.conditions rule90_nondegenerate.body rule90_nondegenerate.result rule90_nondegenerate.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule90_nondegenerate, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed,
    String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self,
    ite_true, ite_false, true_and, and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero] at hc hF ⊢
  generalize env "f" = f, env "m" = m, env "d" = d, env "e" = e, env "n" = n, env "q" = q,
      env "a" = a, env "c" = c, env "n2" = n2 at *
  obtain ⟨rfl, -, H1, H2, H3, H4, H5, H6, H7, Hg1⟩ := hc
  obtain ⟨⟨H8, H9, H10⟩, H11, H12⟩ := hF
  have hp1 := L.shift (v := x) (e := 2 * n) (r := P.pow x n ^ 2) 2 0 H9 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, mul_one])
  simp only [hp1.2] at H12 ⊢
  have hn1 : P.pow x n ^ 2 * c + a ≠ 0 := fun h => H12 (by linear_combination h)
  have hn2 : c * (P.pow x n ^ 2 * c + a) ≠ 0 := by
    rw [show c * (P.pow x n ^ 2 * c + a) = c * (P.pow x n ^ 2 * c + a) by ring]
    exact mul_ne_zero (H7) (hn1)
  have hn3 : P.pow x n * c - I.root (-1 * a * c) 2 ≠ 0 := fun h => hn2 (by
    linear_combination (P.pow x n * c + I.root (-1 * a * c) 2) * h + 1
        * L.root_sq _ (L.root_of_nonneg _ Hg1))
  have hn4 : I.root (-1 * a * c) 2 + -1 * c
      * P.pow x n ≠ 0 := fun h => hn3 (by linear_combination -h)
  have hn5 : P.pow x n * c + I.root (-1 * a * c) 2 ≠ 0 := fun h => hn2 (by
    linear_combination (P.pow x n * c - I.root (-1 * a * c) 2) * h + 1
        * L.root_sq _ (L.root_of_nonneg _ Hg1))
  have hn6 : I.root (-1 * a * c) 2 + c * P.pow x n ≠ 0 := fun h => hn5 (by linear_combination h)
  have hn7 : 2 * I.root (-1 * a * c) 2 ≠ 0 := by
    rw [show 2 * I.root (-1 * a * c) 2 = 2 * I.root (-1 * a * c) 2 by ring]
    exact mul_ne_zero (by norm_num) ((L.root_ne (L.root_of_nonneg _ Hg1) (mul_ne_zero (mul_ne_zero (by norm_num) (H6)) (H7))))
  refine ⟨⟨⟨⟨H8, H9, H10⟩, ⟨(L.root_of_nonneg _ Hg1), H9⟩, hn4⟩, ⟨H8, H9, H10⟩,
      ⟨(L.root_of_nonneg _ Hg1), H9⟩, hn6⟩, ⟨⟨(L.root_of_nonneg _ Hg1), hn7⟩,
      (L.root_of_nonneg _ Hg1), hn7⟩, ?_⟩
  have hx1 : I.root (-1 * a
      * c) 2 ≠ 0 := (L.root_ne (L.root_of_nonneg _ Hg1) (mul_ne_zero (mul_ne_zero (by norm_num) (H6)) (H7)))
  have hs1 := L.root_sq _ (L.root_of_nonneg _ Hg1)
  generalize P.pow (f * x) m = X1 at *
  generalize P.pow x n = X2 at *
  generalize P.pow (d + e * X2) q = X3 at *
  generalize I.root (-1 * a * c) 2 = X4 at *
  have hd_hs1 : -c ≠ 0 := by simp only [ne_eq, neg_eq_zero, not_false_eq_true, *]
  obtain rfl : a = X4 ^ 2 / -c := (eq_div_iff hd_hs1).2 (by linear_combination -hs1)
  generalize eD1 : X4 + -1 * c * X2 = D1 at *
  generalize eD2 : X4 + c * X2 = D2 at *
  generalize eD3 : X4 ^ 2 / -c + c * X2 ^ 2 = D3 at *
  field_simp
  subst eD1 eD2 eD3
  field_simp
  ring

theorem rule90_nondegenerate_v2fractional_real : CRule.HoldsFX rule90_nondegenerate.heads rule90_nondegenerate .real :=
  ⟨by simp [Supported, rule90_nondegenerate.heads, rule90.heads],
      fun E _ => rule90_nondegenerate_linear (Laws.realWith E)⟩

theorem rule90_nondegenerate_v2fractional_complex : CRule.HoldsFX rule90_nondegenerate.heads rule90_nondegenerate .complex :=
  ⟨by simp [Supported, rule90_nondegenerate.heads, rule90.heads],
      fun E _ => rule90_nondegenerate_linear (Laws.complexWith E)⟩

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

/-- `rule91` where the denominators of the result are not zero. -/
def rule91_nondegenerate : CRule := {rule91 with
  id := rule91.id ++ "_nondegenerate"
  conditions := rule91.conditions ++ [.ne (.var "n") (.int 0)]}

/-- The heads `rule91_nondegenerate` uses, with their registered meanings. -/
noncomputable def rule91_nondegenerate.heads : List HeadSem := rule91.heads

theorem rule91_nondegenerate_reduction [CharZero 𝕜] (L : Laws I P) (O : OrderLaws I) :
    AntiderivRecHoldsF I P "x" rule91_nondegenerate.conditions rule91_nondegenerate.body
        rule91_nondegenerate.result rule91_nondegenerate.integrals := by
  refine L.reduction (derivative% rule91_nondegenerate) rfl (by decide) fun env hc x hF => ?_
  simp only [rule91_nondegenerate, rule91, List.cons_append, List.nil_append, Conds, CondVal, Doms,
    Dom, val, withHoles, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and, and_true,
    Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, Smooth] at hc hF ⊢
  generalize env "f" = f, env "m" = m, env "d" = d, env "e" = e, env "n" = n, env "a" = a,
      env "b" = b, env "c" = c, env "n2" = n2, env "p" = p at *
  obtain ⟨rfl, H1, -, ⟨k1, hi1⟩, Ho1, H2, H3, H4, H5, H6, H7, H8, H9, H10⟩ := hc
  obtain rfl : p = (k1 : 𝕜) - 1 := by linear_combination hi1
  obtain ⟨⟨H11, H12⟩, ⟨H13, H14⟩, H15⟩ := hF
  have hp1 := L.shift (v := x) (e := 2 * n) (r := P.pow x n ^ 2) 2 0 H12 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, mul_one])
  have hp2 := L.shift (v := f * x) (e := m + 1) (r := P.pow (f * x) m * (f * x)) 1 1 H11 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp3 := L.shift (v := f * x) (e := m + 1 + -1) (r := P.pow (f * x) m) 1 0 H11 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp4 := L.shift (v := x) (e := n + -1) (r := P.pow x n * x⁻¹) 1 (-1) H12 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp5 := L.shift (v := x) (e := 2 * n + -1) (r := P.pow x n ^ 2 * x⁻¹) 2 (-1) H12 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2] at H15 ⊢
  have hn1 : P.pow x n ^ 2 * c + P.pow x n
      * b + a ≠ 0 := fun h => (L.pow.ne_zero _ _ H15) (by linear_combination h)
  have hz1 : (P.pow x n ^ 2 * c + P.pow x n * b + a) ^ (k1 - 1) = (P.pow x n ^ 2 * c + P.pow x n
      * b + a) ^ k1 * (P.pow x n ^ 2 * c + P.pow x n
      * b + a)⁻¹ := zpow_shift (n := k1) hn1 1 (-1) (by ring) (by simp only [zpow_neg, zpow_ofNat,
      pow_one])
  have hp6 := L.int_pow (v := a + b * P.pow x n + c
      * P.pow x n ^ 2) (e := (k1 : 𝕜) - 1) (r := (P.pow x n ^ 2 * c + P.pow x n * b + a) ^ k1
      * (P.pow x n ^ 2 * c + P.pow x n * b + a)⁻¹) (k1 - 1) (L.pow.ne_zero _ _ H15)
      (by push_cast; ring) (by
      rw [show a + b * P.pow x n + c * P.pow x n ^ 2 = (P.pow x n ^ 2 * c + P.pow x n
          * b + a) by ring, hz1])
  have hp7 := L.int_pow (v := a + b * P.pow x n + c
      * P.pow x n ^ 2) (e := (k1 : 𝕜) - 1 + 1) (r := (P.pow x n ^ 2 * c + P.pow x n
      * b + a) ^ k1) k1 ((L.pow.ne_zero _ _ H15))
      (by ring) (by
      rw [show a + b * P.pow x n + c * P.pow x n ^ 2 = (P.pow x n ^ 2 * c + P.pow x n
          * b + a) by ring, ])
  have hp8 := L.int_pow (v := a + b * P.pow x n + c
      * P.pow x n ^ 2) (e := (k1 : 𝕜) - 1 + 1 + -1) (r := (P.pow x n ^ 2 * c + P.pow x n
      * b + a) ^ k1 * (P.pow x n ^ 2 * c + P.pow x n * b + a)⁻¹) (k1 - 1) ((L.pow.ne_zero _ _ H15))
      (by push_cast; ring) (by
      rw [show a + b * P.pow x n + c * P.pow x n ^ 2 = (P.pow x n ^ 2 * c + P.pow x n
          * b + a) by ring, hz1])
  simp only [hp6.2, hp7.2, hp8.2]
  have hn2 : (k1 : 𝕜) ≠ 0 := fun h => O.combination _ _ _ _ 1 0 0 (by decide) Ho1 Ho1
      (by push_cast; linear_combination -h)
  have hn3 : 4 * a * c - b ^ 2 ≠ 0 := fun h => H1 (by linear_combination -1 * h)
  have hn4 : a * f * n * ((k1 : 𝕜) - 1 + 1) * (b ^ 2 + -1 * 4 * a * c) ≠ 0 := by
    rw [show a * f * n * ((k1 : 𝕜) - 1 + 1) * (b ^ 2 + -1 * 4 * a * c) = (-1) * a * f * n
        * (k1 : 𝕜) * (4 * a * c - b ^ 2) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (H6)) (H2))
        (H10)) (hn2)) (hn3)
  have hn5 : a * n * ((k1 : 𝕜) - 1 + 1) * (b ^ 2 + -1 * 4 * a * c) ≠ 0 := by
    rw [show a * n * ((k1 : 𝕜) - 1 + 1) * (b ^ 2 + -1 * 4 * a * c) = (-1) * a * n * (k1 : 𝕜) * (4
        * a * c - b ^ 2) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (H6)) (H10)) (hn2)) (hn3)
  refine ⟨⟨⟨H11, ⟨H12, hp1.1⟩, hp7.1⟩, H12⟩, ⟨⟨⟨⟨hp2.1, ⟨H12, hp1.1⟩, hp7.1⟩, H12⟩, hn4⟩, hn5⟩, ?_⟩
  have hx1 : x ≠ 0 := (L.pow.ne_zero _ _ H12)
  have hn6 : P.pow x n ^ 2 * c + P.pow x n * b + a ≠ 0 := fun h => hn1 (by linear_combination h)
  have hn7 : (k1 : 𝕜) - 1 + 1 ≠ 0 := fun h => hn2 (by linear_combination h)
  generalize P.pow (f * x) m = X1 at *
  generalize P.pow x n = X2 at *
  generalize (X2 ^ 2 * c + X2 * b + a) ^ k1 = X3 at *
  generalize eD1 : X2 ^ 2 * c + X2 * b + a = D1 at *
  generalize eD2 : (k1 : 𝕜) - 1 + 1 = D2 at *
  generalize eD3 : b ^ 2 + -1 * 4 * a * c = D3 at *
  field_simp
  subst eD1 eD2 eD3
  ring

theorem rule91_nondegenerate_v2fractional_real :
    CRule.HoldsFX rule91_nondegenerate.heads rule91_nondegenerate .real :=
  ⟨by simp [Supported, rule91_nondegenerate.heads, rule91.heads], fun E _ =>
    rule91_nondegenerate_reduction (Laws.realWith E) (.realWith E)⟩

theorem rule91_nondegenerate_v2fractional_complex :
    CRule.HoldsFX rule91_nondegenerate.heads rule91_nondegenerate .complex :=
  ⟨by simp [Supported, rule91_nondegenerate.heads, rule91.heads], fun E _ =>
    rule91_nondegenerate_reduction (Laws.complexWith E) (.complexWith E)⟩

/-- `rule92` where the denominators of the result are not zero. -/
def rule92_nondegenerate : CRule := {rule92 with
  id := rule92.id ++ "_nondegenerate"
  conditions := rule92.conditions ++ [.ne (.var "n") (.int 0)]}

/-- The heads `rule92_nondegenerate` uses, with their registered meanings. -/
noncomputable def rule92_nondegenerate.heads : List HeadSem := rule92.heads

theorem rule92_nondegenerate_reduction [CharZero 𝕜] (L : Laws I P) (O : OrderLaws I) :
    AntiderivRecHoldsF I P "x" rule92_nondegenerate.conditions rule92_nondegenerate.body
        rule92_nondegenerate.result rule92_nondegenerate.integrals := by
  refine L.reduction (derivative% rule92_nondegenerate) rfl (by decide) fun env hc x hF => ?_
  simp only [rule92_nondegenerate, rule92, List.cons_append, List.nil_append, Conds, CondVal, Doms,
    Dom, val, withHoles, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and, and_true,
    Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, Smooth] at hc hF ⊢
  generalize env "f" = f, env "m" = m, env "d" = d, env "e" = e, env "n" = n, env "a" = a,
      env "c" = c, env "n2" = n2, env "p" = p at *
  obtain ⟨rfl, -, ⟨k1, hi1⟩, Ho1, H1, H2, H3, H4, H5, H6, H7, H8⟩ := hc
  obtain rfl : p = (k1 : 𝕜) - 1 := by linear_combination hi1
  obtain ⟨⟨H9, H10⟩, H11, H12⟩ := hF
  have hp1 := L.shift (v := x) (e := 2 * n) (r := P.pow x n ^ 2) 2 0 H10 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, mul_one])
  have hp2 := L.shift (v := f * x) (e := m + 1) (r := P.pow (f * x) m * (f * x)) 1 1 H9 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp3 := L.shift (v := f * x) (e := m + 1 + -1) (r := P.pow (f * x) m) 1 0 H9 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp4 := L.shift (v := x) (e := 2 * n + -1) (r := P.pow x n ^ 2 * x⁻¹) 2 (-1) H10 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp5 := L.shift (v := x) (e := n + -1) (r := P.pow x n * x⁻¹) 1 (-1) H10 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2] at H12 ⊢
  have hn1 : P.pow x n ^ 2 * c + a ≠ 0 := fun h => (L.pow.ne_zero _ _ H12) (by linear_combination h)
  have hz1 : (P.pow x n ^ 2 * c + a) ^ (k1 - 1) = (P.pow x n ^ 2 * c + a) ^ k1 * (P.pow x n ^ 2
      * c + a)⁻¹ := zpow_shift (n := k1) hn1 1 (-1) (by ring) (by simp only [zpow_neg, zpow_ofNat,
      pow_one])
  have hp6 := L.int_pow (v := a + c * P.pow x n ^ 2) (e := (k1 : 𝕜) - 1) (r := (P.pow x n ^ 2
      * c + a) ^ k1 * (P.pow x n ^ 2 * c + a)⁻¹) (k1 - 1) (L.pow.ne_zero _ _ H12)
      (by push_cast; ring) (by
      rw [show a + c * P.pow x n ^ 2 = (P.pow x n ^ 2 * c + a) by ring, hz1])
  have hp7 := L.int_pow (v := a + c * P.pow x n ^ 2) (e := (k1 : 𝕜) - 1 + 1) (r := (P.pow x n ^ 2
      * c + a) ^ k1) k1 ((L.pow.ne_zero _ _ H12))
      (by ring) (by
      rw [show a + c * P.pow x n ^ 2 = (P.pow x n ^ 2 * c + a) by ring, ])
  have hp8 := L.int_pow (v := a + c
      * P.pow x n ^ 2) (e := (k1 : 𝕜) - 1 + 1 + -1) (r := (P.pow x n ^ 2 * c + a) ^ k1
      * (P.pow x n ^ 2 * c + a)⁻¹) (k1 - 1) ((L.pow.ne_zero _ _ H12))
      (by push_cast; ring) (by
      rw [show a + c * P.pow x n ^ 2 = (P.pow x n ^ 2 * c + a) by ring, hz1])
  simp only [hp6.2, hp7.2, hp8.2]
  have hn2 : (k1 : 𝕜) ≠ 0 := fun h => O.combination _ _ _ _ 1 0 0 (by decide) Ho1 Ho1
      (by push_cast; linear_combination -h)
  have hn3 : 2 * a * f * n * ((k1 : 𝕜) - 1 + 1) ≠ 0 := by
    rw [show 2 * a * f * n * ((k1 : 𝕜) - 1 + 1) = 2 * a * f * n * (k1 : 𝕜) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (H5)) (H1)) (H8)) (hn2)
  have hn4 : 2 * a * n * ((k1 : 𝕜) - 1 + 1) ≠ 0 := by
    rw [show 2 * a * n * ((k1 : 𝕜) - 1 + 1) = 2 * a * n * (k1 : 𝕜) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (H5)) (H8)) (hn2)
  refine ⟨⟨⟨H9, hp1.1, hp7.1⟩, H10⟩, ⟨⟨⟨⟨hp2.1, hp1.1, hp7.1⟩, H10⟩, hn3⟩, hn4⟩, ?_⟩
  have hx1 : x ≠ 0 := (L.pow.ne_zero _ _ H10)
  have hn5 : P.pow x n ^ 2 * c + a ≠ 0 := fun h => hn1 (by linear_combination h)
  have hn6 : (k1 : 𝕜) - 1 + 1 ≠ 0 := fun h => hn2 (by linear_combination h)
  generalize P.pow (f * x) m = X1 at *
  generalize P.pow x n = X2 at *
  generalize (X2 ^ 2 * c + a) ^ k1 = X3 at *
  generalize eD1 : X2 ^ 2 * c + a = D1 at *
  generalize eD2 : (k1 : 𝕜) - 1 + 1 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rule92_nondegenerate_v2fractional_real :
    CRule.HoldsFX rule92_nondegenerate.heads rule92_nondegenerate .real :=
  ⟨by simp [Supported, rule92_nondegenerate.heads, rule92.heads], fun E _ =>
    rule92_nondegenerate_reduction (Laws.realWith E) (.realWith E)⟩

theorem rule92_nondegenerate_v2fractional_complex :
    CRule.HoldsFX rule92_nondegenerate.heads rule92_nondegenerate .complex :=
  ⟨by simp [Supported, rule92_nondegenerate.heads, rule92.heads], fun E _ =>
    rule92_nondegenerate_reduction (Laws.complexWith E) (.complexWith E)⟩

end

end OSR.Rubi.S1_2_3_4
