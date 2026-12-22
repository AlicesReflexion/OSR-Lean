module

public import OSR.Toolkit.LinearCombination
public import OSR.Calculus
public import OSR.Expr
public import OSR.Registry
public import OSR.Rubi.C1.S1_2_3_4.Stated2
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.PolyLog
public import OSR.Toolkit.PowerSuccSubstitution
public import OSR.Toolkit.RootSubstitution
public import OSR.Toolkit.RootLeaves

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
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit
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

end

end OSR.Rubi.S1_2_3_4
