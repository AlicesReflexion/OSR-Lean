module

public import OSR.Calculus
public import OSR.Expr
public import OSR.Registry
public import OSR.Rubi.C1.S1_1_2_13.Stated2
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.RootLeaves
public import OSR.Toolkit.LawsWithHeads

@[expose] public section
noncomputable section

/-! # Rubi section 1.1.2.13: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S1_1_2_13

/-! Roots of a linear term -/

section

open OSR OSR.Calculus OSR.FractionalPower

theorem rule5_substF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (K : PowerCalc I P)
    (A : PowerAlg I P) (L : PowerRoot P) (D : ReadsDenominator I) :
    AntiderivSubstHoldsF I P rule5.x rule5.conditions rule5.body rule5.result
      rule5.integrals rule5.substs :=
  antiderivSubstHoldsF_root K A D (.inr (.inl ⟨"e", by decide, by decide, fun _ hc => ne_zero_of_ne
  (hc _ (List.mem_of_getElem? (i := 3) rfl)), rfl, rfl⟩)) (by decide) (fun _ hc => (hc _
  (List.mem_of_getElem? (i := 1) rfl)).2)
    fun env hc q v y w r => .mul_right (.mul_right (.mul_left (.fn _ (.cons (.var_scaled K r
    (ne_zero_of_ne (hc _ (List.mem_of_getElem? (i := 3) rfl)))) .nil)) (.root_pow K r)) (.pow
    (.root_scaled K r (ne_zero_of_ne (hc _ (List.mem_of_getElem? (i := 3) rfl)))) (.var rfl) (by
    decide))) (.pow (.app2 _ (.var rfl) (.root_lit' K r (ne_zero_of_ne (hc _ (List.mem_of_getElem?
    (i := 3) rfl))))) (.var rfl) (by decide))

theorem rule5_v2fractional_real : CRule.HoldsFX rule5.heads rule5 .real :=
  ⟨by simp [Supported, rule5.heads, Heads.polyQ, Heads.denominator], fun E hE => rule5_substF (PowerCalc.realWith E)
    (Toolkit.PowerAlg.realWith E) (PowerRoot.realWith E)
    (hE Heads.denominator (by simp [rule5.heads]) _ rfl)⟩

theorem rule5_v2fractional_complex : CRule.HoldsFX rule5.heads rule5 .complex :=
  ⟨by simp [Supported, rule5.heads, Heads.polyQ, Heads.denominator], fun E hE => rule5_substF (PowerCalc.complexWith E)
    (Toolkit.PowerAlg.complexWith E) (PowerRoot.complexWith E)
    (hE Heads.denominator (by simp [rule5.heads]) _ rfl)⟩

end

end OSR.Rubi.S1_1_2_13
