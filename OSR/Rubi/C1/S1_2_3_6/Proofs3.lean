module

public import OSR.Toolkit.LinearCombination
public import OSR.Calculus
public import OSR.Expr
public import OSR.Registry
public import OSR.Rubi.C1.S1_2_3_6.Stated3
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.CarriedIntegrand
public import OSR.Toolkit.PolyLog
public import OSR.Toolkit.PowerSuccSubstitution
public import OSR.Toolkit.RootSubstitution

@[expose] public section
noncomputable section

/-! # Rubi section 1.2.3.6: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S1_2_3_6

/-! Rules whose substitution is `y = x ^ n`. -/

section

open OSR OSR.Calculus OSR.FractionalPower

theorem rule1_substF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (K : PowerCalc I P)
    (A : PowerAlg I P) : AntiderivSubstHoldsF I P rule1.x rule1.conditions rule1.body rule1.result
      rule1.integrals rule1.substs :=
  antiderivSubstHoldsF_power K A "n" (by decide) (fun _ hc => ne_zero_of_ne (hc _
  (List.mem_of_getElem? (i := 6) rfl)))
    fun env hc hn v hv => .mul_right (.factor_mul (fun _ => power_factor (hc _
    (List.mem_of_getElem? (i := 1) rfl))) (.fn _ (.cons .power_self .nil))) (.pow (.app2 _ (.app2 _
    (.var rfl) (.app2 _ (.var rfl) .power_self)) (.app2 _ (.var rfl) (.power_two K A hv (hc _
    (List.mem_of_getElem? (i := 0) rfl))))) (.var rfl) (by decide))

theorem rule1_v2fractional_real : CRule.HoldsFX rule1.heads rule1 .real :=
  ⟨by simp [Supported, rule1.heads, Heads.polyQ], fun E _ =>
    rule1_substF (PowerCalc.realWith E) (Toolkit.PowerAlg.realWith E)⟩

theorem rule1_v2fractional_complex : CRule.HoldsFX rule1.heads rule1 .complex :=
  ⟨by simp [Supported, rule1.heads, Heads.polyQ], fun E _ =>
    rule1_substF (PowerCalc.complexWith E) (Toolkit.PowerAlg.complexWith E)⟩

theorem rule5_substF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (K : PowerCalc I P)
    (A : PowerAlg I P) : AntiderivSubstHoldsF I P rule5.x rule5.conditions rule5.body rule5.result
      rule5.integrals rule5.substs :=
  antiderivSubstHoldsF_power K A "n" (by decide) (fun _ hc => ne_zero_of_ne (hc _
  (List.mem_of_getElem? (i := 7) rfl)))
    fun env hc hn v hv => .mul_right (.mul_right (.power K A hv (hc _ (List.mem_of_getElem? (i :=
    2) rfl)) hn) (.fn _ (.cons .power_self .nil))) (.pow (.app2 _ (.app2 _ (.var rfl) (.app2 _
    (.var rfl) .power_self)) (.app2 _ (.var rfl) (.power_two K A hv (hc _ (List.mem_of_getElem? (i
    := 0) rfl))))) (.var rfl) (by decide))

theorem rule5_v2fractional_real : CRule.HoldsFX rule5.heads rule5 .real :=
  ⟨by simp [Supported, rule5.heads, Heads.polyQ], fun E _ =>
    rule5_substF (PowerCalc.realWith E) (Toolkit.PowerAlg.realWith E)⟩

theorem rule5_v2fractional_complex : CRule.HoldsFX rule5.heads rule5 .complex :=
  ⟨by simp [Supported, rule5.heads, Heads.polyQ], fun E _ =>
    rule5_substF (PowerCalc.complexWith E) (Toolkit.PowerAlg.complexWith E)⟩

end

/-! Rules whose substitution is `y = x ^ (m + 1)`. -/

section

open OSR OSR.Calculus OSR.FractionalPower

theorem rule22_substF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (K : PowerCalc I P)
    (A : PowerAlg I P) : AntiderivSubstHoldsF I P rule22.x rule22.conditions rule22.body rule22.result
      rule22.integrals rule22.substs :=
  antiderivSubstHoldsF_power_succ K A "m" (by decide) (fun _ hc => (K.int_over_succ (hc _
  (List.mem_of_getElem? (i := 2) rfl))).1)
    fun env hc v hv => .mul_right (.factor_mul (fun _ => eval_power_self) (.fn _ (.cons
    (.power_over K A hv (K.int_over_succ (hc _ (List.mem_of_getElem? (i := 2) rfl))) trivial rfl)
    .nil))) (.pow (.app2 _ (.app2 _ (.var rfl) (.app2 _ (.var rfl) (.power_over K A hv
    (K.int_over_succ (hc _ (List.mem_of_getElem? (i := 2) rfl))) trivial rfl))) (.app2 _ (.var rfl)
    (.power_over K A hv (K.succ_two (K.int_over_succ (hc _ (List.mem_of_getElem? (i := 2) rfl)))
    (hc _ (List.mem_of_getElem? (i := 0) rfl))) ⟨trivial, trivial⟩ (K.eval_two (hc _
    (List.mem_of_getElem? (i := 0) rfl)))))) (.var rfl) (by decide))

theorem rule22_v2fractional_real : CRule.HoldsFX rule22.heads rule22 .real :=
  ⟨by simp [Supported, rule22.heads, Heads.polyQ], fun E _ =>
    rule22_substF (PowerCalc.realWith E) (Toolkit.PowerAlg.realWith E)⟩

theorem rule22_v2fractional_complex : CRule.HoldsFX rule22.heads rule22 .complex :=
  ⟨by simp [Supported, rule22.heads, Heads.polyQ], fun E _ =>
    rule22_substF (PowerCalc.complexWith E) (Toolkit.PowerAlg.complexWith E)⟩

end

/-! Rules whose substitution is `y = u ^ (1/k)`, `k` the denominator of an exponent. -/

section

open OSR OSR.Calculus OSR.FractionalPower

theorem rule18_substF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (K : PowerCalc I P)
    (A : PowerAlg I P) (L : PowerRoot P) (D : ReadsDenominator I) :
    AntiderivSubstHoldsF I P rule18.x rule18.conditions rule18.body rule18.result
      rule18.integrals rule18.substs :=
  antiderivSubstHoldsF_root K A D (.inl ⟨rfl, rfl⟩) (by decide) (fun _ hc => (hc _
  (List.mem_of_getElem? (i := 3) rfl)).2)
    fun env hc q v y w r => .mul_right (.mul_right (.root_any K L r) (.fn _ (.cons (.root_var K r)
    .nil))) (.pow (.app2 _ (.app2 _ (.var rfl) (.app2 _ (.var rfl) (.root_pow K r))) (.app2 _ (.var
    rfl) (.root_any L r (r.times_two (hc _ (List.mem_of_getElem? (i := 0) rfl)))))) (.var rfl) (by
    decide))

theorem rule18_v2fractional_real : CRule.HoldsFX rule18.heads rule18 .real :=
  ⟨by simp [Supported, rule18.heads, Heads.polyQ, Heads.denominator], fun E hE => rule18_substF (PowerCalc.realWith E)
    (Toolkit.PowerAlg.realWith E) (PowerRoot.realWith E)
    (hE Heads.denominator (by simp [rule18.heads]) _ rfl)⟩

theorem rule18_v2fractional_complex : CRule.HoldsFX rule18.heads rule18 .complex :=
  ⟨by simp [Supported, rule18.heads, Heads.polyQ, Heads.denominator], fun E hE => rule18_substF (PowerCalc.complexWith E)
    (Toolkit.PowerAlg.complexWith E) (PowerRoot.complexWith E)
    (hE Heads.denominator (by simp [rule18.heads]) _ rfl)⟩

end

end OSR.Rubi.S1_2_3_6

/-! ### Results that are linear combinations of integrals -/

namespace OSR.Rubi.S1_2_3_6

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem listRule19_linear [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" listRule19.conditions listRule19.body listRule19.result listRule19.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [listRule19, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, true_and, and_true, Bool.and_false, Bool.false_eq_true,
    false_and, false_or, Int.cast_ofNat, Int.cast_zero] at hc hF ⊢
  generalize env "d" = d, env "m" = m, env "a" = a, env "b" = b, env "n" = n, env "c" = c,
      env "n2" = n2, env "p" = p at *
  obtain ⟨rfl, H1, H2, H3, H4, H5, H6, H7⟩ := hc
  obtain ⟨⟨H8, H9⟩, ⟨H10, H11⟩, H12⟩ := hF
  exact ⟨⟨⟨H8, H9⟩, ⟨H10, H11⟩, H12⟩, rfl⟩

theorem listRule19_v2fractional_real : CRule.HoldsFX listRule19.heads listRule19 .real :=
  ⟨by simp [Supported, listRule19.heads], fun E _ => listRule19_linear (Laws.realWith E)⟩

theorem listRule19_v2fractional_complex : CRule.HoldsFX listRule19.heads listRule19 .complex :=
  ⟨by simp [Supported, listRule19.heads], fun E _ => listRule19_linear (Laws.complexWith E)⟩

theorem listRule11_linear [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" listRule11.conditions listRule11.body listRule11.result listRule11.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [listRule11, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, true_and, and_true, Bool.and_false, Bool.false_eq_true,
    false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff] at hc hF ⊢
  generalize env "d" = d, env "m" = m, env "n" = n, env "a" = a, env "b" = b, env "c" = c,
      env "n2" = n2 at *
  obtain ⟨rfl, H1, ⟨k1, rfl⟩, Hg1, -, H2, H3, H4, H5, H6⟩ := hc
  obtain ⟨⟨H7, H8, H9⟩, ⟨H10, H11⟩, H12⟩ := hF
  exact ⟨⟨⟨H7, H8, H9⟩, ⟨H8, H11⟩, H12⟩, rfl⟩

theorem listRule11_v2fractional_real : CRule.HoldsFX listRule11.heads listRule11 .real :=
  ⟨by simp [Supported, listRule11.heads, Heads.polyQ],
      fun E _ => listRule11_linear (Laws.realWith E)⟩

theorem listRule11_v2fractional_complex : CRule.HoldsFX listRule11.heads listRule11 .complex :=
  ⟨by simp [Supported, listRule11.heads, Heads.polyQ],
      fun E _ => listRule11_linear (Laws.complexWith E)⟩

end

end OSR.Rubi.S1_2_3_6
