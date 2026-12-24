module

public import OSR.Calculus
public import OSR.Expr
public import OSR.Registry
public import OSR.Rubi.C1.S1_1_2_8.Stated2
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.RootSubstitution
public import OSR.Toolkit.RootLeaves
public import OSR.Toolkit.LawsWithHeads

@[expose] public section
noncomputable section

/-! # Rubi section 1.1.2.8: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S1_1_2_8

/-! Rules whose substitution is `y = u ^ (1/k)`, `k` the denominator of an exponent. -/

section

open OSR OSR.Calculus OSR.FractionalPower

theorem rule104_substF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (K : PowerCalc I P)
    (A : PowerAlg I P) (L : PowerRoot P) (D : ReadsDenominator I) :
    AntiderivSubstHoldsF I P rule104.x rule104.conditions rule104.body rule104.result
      rule104.integrals rule104.substs :=
  antiderivSubstHoldsF_root K A D (.inr (.inl ⟨"e", by decide, by decide, fun _ hc => ne_zero_of_ne
  (hc _ (List.mem_of_getElem? (i := 4) rfl)), rfl, rfl⟩)) (by decide) (fun _ hc => (hc _
  (List.mem_of_getElem? (i := 2) rfl)).2)
    fun env hc q v y w r => .mul_right (.mul_right (.root_pow K r) (.pow (.root_scaled K r
    (ne_zero_of_ne (hc _ (List.mem_of_getElem? (i := 4) rfl)))) (.var rfl) (by decide))) (.pow
    (.app2 _ (.var rfl) (.root_lit' K r (ne_zero_of_ne (hc _ (List.mem_of_getElem? (i := 4)
    rfl))))) (.var rfl) (by decide))

theorem rule104_v2fractional_real : CRule.HoldsFX rule104.heads rule104 .real :=
  ⟨by simp [Supported, rule104.heads, Heads.denominator], fun E hE => rule104_substF (PowerCalc.realWith E)
    (Toolkit.PowerAlg.realWith E) (PowerRoot.realWith E)
    (hE Heads.denominator (by simp [rule104.heads]) _ rfl)⟩

theorem rule104_v2fractional_complex : CRule.HoldsFX rule104.heads rule104 .complex :=
  ⟨by simp [Supported, rule104.heads, Heads.denominator], fun E hE => rule104_substF (PowerCalc.complexWith E)
    (Toolkit.PowerAlg.complexWith E) (PowerRoot.complexWith E)
    (hE Heads.denominator (by simp [rule104.heads]) _ rfl)⟩

end

/-! Roots of a linear term -/

section

open OSR OSR.Calculus OSR.FractionalPower

theorem rule47_substF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (K : PowerCalc I P)
    (A : PowerAlg I P) (L : PowerRoot P) (D : ReadsDenominator I) :
    AntiderivSubstHoldsF I P rule47.x rule47.conditions rule47.body rule47.result
      rule47.integrals rule47.substs :=
  antiderivSubstHoldsF_root K A D (.inr (.inr ⟨"c", "d", by decide, by decide, by decide, fun _ hc
  => ne_zero_of_ne (hc _ (List.mem_of_getElem? (i := 6) rfl)), rfl, rfl⟩)) (by decide) (fun _ hc =>
  (hc _ (List.mem_of_getElem? (i := 0) rfl)).2)
    fun env hc q v y w r => .mul_right (.swap (.pow (.var_linear K r (ne_zero_of_ne (hc _
    (List.mem_of_getElem? (i := 6) rfl)))) (.var rfl) (by decide)) (.root_pow K r)) (.pow (.square
    K r (ne_zero_of_ne (hc _ (List.mem_of_getElem? (i := 6) rfl)))) (.var rfl) (by decide))

theorem rule47_v2fractional_real : CRule.HoldsFX rule47.heads rule47 .real :=
  ⟨by simp [Supported, rule47.heads, Heads.denominator], fun E hE => rule47_substF (PowerCalc.realWith E)
    (Toolkit.PowerAlg.realWith E) (PowerRoot.realWith E)
    (hE Heads.denominator (by simp [rule47.heads]) _ rfl)⟩

theorem rule47_v2fractional_complex : CRule.HoldsFX rule47.heads rule47 .complex :=
  ⟨by simp [Supported, rule47.heads, Heads.denominator], fun E hE => rule47_substF (PowerCalc.complexWith E)
    (Toolkit.PowerAlg.complexWith E) (PowerRoot.complexWith E)
    (hE Heads.denominator (by simp [rule47.heads]) _ rfl)⟩

end

end OSR.Rubi.S1_1_2_8
