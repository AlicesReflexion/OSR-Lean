module

public import OSR.Toolkit.LinearCombination
public import OSR.Calculus
public import OSR.Expr
public import OSR.Registry
public import OSR.Rubi.C9.S9_3.Stated4
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.LiteralSubstitution
public import OSR.Toolkit.CarriedIntegrand
public import OSR.Toolkit.RootSubstitution
public import OSR.Toolkit.LawsWithHeads

@[expose] public section
noncomputable section

/-! # Rubi section 9.3: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S9_3

/-! Rules that only undo a linear substitution. -/

section

open OSR OSR.Calculus OSR.FractionalPower

theorem rule52_v2fractional_real : CRule.HoldsFX rule52.heads rule52 .real :=
  ⟨by simp [Supported, rule52.heads], fun E _ =>
    antiderivSubstHoldsF_linear (PowerCalc.realWith E) "a" "b" rfl rfl (List.mem_of_getElem? (i := 0) rfl)⟩

theorem rule52_v2fractional_complex : CRule.HoldsFX rule52.heads rule52 .complex :=
  ⟨by simp [Supported, rule52.heads], fun E _ =>
    antiderivSubstHoldsF_linear (PowerCalc.complexWith E) "a" "b" rfl rfl (List.mem_of_getElem? (i := 0) rfl)⟩

end

/-! Rules whose substitution is `y = x ^ n`. -/

section

open OSR OSR.Calculus OSR.FractionalPower

theorem rule54_substF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (K : PowerCalc I P)
    (A : PowerAlg I P) : AntiderivSubstHoldsF I P rule54.x rule54.conditions rule54.body rule54.result
      rule54.integrals rule54.substs :=
  antiderivSubstHoldsF_power K A "k" (by decide) (fun _ hc => K.ne_zero_of_div (hc _
  (List.mem_of_getElem? (i := 4) rfl)))
    fun env hc hn v hv => .swap (.fn _ (.cons .power_self .nil)) (.power K A hv (hc _
    (List.mem_of_getElem? (i := 4) rfl)) hn)

theorem rule54_v2fractional_real : CRule.HoldsFX rule54.heads rule54 .real :=
  ⟨by simp [Supported, rule54.heads], fun E _ =>
    rule54_substF (PowerCalc.realWith E) (Toolkit.PowerAlg.realWith E)⟩

theorem rule54_v2fractional_complex : CRule.HoldsFX rule54.heads rule54 .complex :=
  ⟨by simp [Supported, rule54.heads], fun E _ =>
    rule54_substF (PowerCalc.complexWith E) (Toolkit.PowerAlg.complexWith E)⟩

end

/-! Rules whose substitution is `y = u ^ (1/k)`, `k` the denominator of an exponent. -/

section

open OSR OSR.Calculus OSR.FractionalPower

theorem rule55_substF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (K : PowerCalc I P)
    (A : PowerAlg I P) (L : PowerRoot P) (D : ReadsDenominator I) :
    AntiderivSubstHoldsF I P rule55.x rule55.conditions rule55.body rule55.result
      rule55.integrals rule55.substs :=
  antiderivSubstHoldsF_root K A D (.inl ⟨rfl, rfl⟩) (by decide) (fun _ hc => (hc _
  (List.mem_of_getElem? (i := 0) rfl)).2)
    fun env hc q v y w r => .mul_right (.root_pow K r) (.fn _ (.cons (.root_var K r) .nil))

theorem rule55_v2fractional_real : CRule.HoldsFX rule55.heads rule55 .real :=
  ⟨by simp [Supported, rule55.heads, Heads.denominator], fun E hE => rule55_substF (PowerCalc.realWith E)
    (Toolkit.PowerAlg.realWith E) (PowerRoot.realWith E)
    (hE Heads.denominator (by simp [rule55.heads]) _ rfl)⟩

theorem rule55_v2fractional_complex : CRule.HoldsFX rule55.heads rule55 .complex :=
  ⟨by simp [Supported, rule55.heads, Heads.denominator], fun E hE => rule55_substF (PowerCalc.complexWith E)
    (Toolkit.PowerAlg.complexWith E) (PowerRoot.complexWith E)
    (hE Heads.denominator (by simp [rule55.heads]) _ rfl)⟩

end

end OSR.Rubi.S9_3

/-! ### Results that are linear combinations of integrals -/

namespace OSR.Rubi.S9_3

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule47_linear [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule47.conditions rule47.body rule47.result rule47.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule47, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, true_and, and_true, Bool.false_eq_true, false_and, false_or,
    Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_zero] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "n" = n at *
  obtain ⟨⟨k1, rfl⟩, Hg1, H1, H2⟩ := hc
  obtain ⟨H3, H4, H5⟩ := hF
  exact ⟨H3, H4, H5⟩

theorem rule47_v2fractional_real : CRule.HoldsFX rule47.heads rule47 .real :=
  ⟨by simp [Supported, rule47.heads], fun E _ => rule47_linear (Laws.realWith E)⟩

theorem rule47_v2fractional_complex : CRule.HoldsFX rule47.heads rule47 .complex :=
  ⟨by simp [Supported, rule47.heads], fun E _ => rule47_linear (Laws.complexWith E)⟩

theorem rule50_linear [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule50.conditions rule50.body rule50.result rule50.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule50, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, true_and, and_true, Bool.and_false, Bool.false_eq_true,
    false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_ofNat, Int.cast_zero] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "n" = n, env "c" = c, env "n2" = n2 at *
  obtain ⟨rfl, ⟨k1, rfl⟩, Hg1, H1, H2⟩ := hc
  obtain ⟨H3, ⟨H4, H5⟩, H6⟩ := hF
  exact ⟨⟨H3, ⟨H4, H5⟩, H6⟩, rfl⟩

theorem rule50_v2fractional_real : CRule.HoldsFX rule50.heads rule50 .real :=
  ⟨by simp [Supported, rule50.heads], fun E _ => rule50_linear (Laws.realWith E)⟩

theorem rule50_v2fractional_complex : CRule.HoldsFX rule50.heads rule50 .complex :=
  ⟨by simp [Supported, rule50.heads], fun E _ => rule50_linear (Laws.complexWith E)⟩

theorem rule62_linear [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule62.conditions rule62.body rule62.result rule62.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule62, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, true_and, and_true, Bool.false_eq_true, false_and, false_or,
    Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_zero] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "n" = n at *
  obtain ⟨⟨k1, rfl⟩, Hg1, -, H1, H2⟩ := hc
  obtain ⟨⟨H3, H4⟩, ⟨H5, H6⟩, H7⟩ := hF
  exact ⟨⟨H3, H4⟩, ⟨H3, H6⟩, H7⟩

theorem rule62_v2fractional_real : CRule.HoldsFX rule62.heads rule62 .real :=
  ⟨by simp [Supported, rule62.heads, Heads.polyQ], fun E _ => rule62_linear (Laws.realWith E)⟩

theorem rule62_v2fractional_complex : CRule.HoldsFX rule62.heads rule62 .complex :=
  ⟨by simp [Supported, rule62.heads, Heads.polyQ], fun E _ => rule62_linear (Laws.complexWith E)⟩

end

end OSR.Rubi.S9_3
