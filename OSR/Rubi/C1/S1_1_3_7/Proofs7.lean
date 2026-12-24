module

public import OSR.Calculus
public import OSR.Expr
public import OSR.Registry
public import OSR.Rubi.C1.S1_1_3_7.Stated5
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.RootLeaves
public import OSR.Toolkit.LawsWithHeads

@[expose] public section
noncomputable section

/-! # Rubi section 1.1.3.7: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S1_1_3_7

/-! Roots of a linear term -/

section

open OSR OSR.Calculus OSR.FractionalPower

theorem rule53_substF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (K : PowerCalc I P)
    (A : PowerAlg I P) (L : PowerRoot P) (D : ReadsDenominator I) :
    AntiderivSubstHoldsF I P rule53.x rule53.conditions rule53.body rule53.result
      rule53.integrals rule53.substs :=
  antiderivSubstHoldsF_root K A D (.inr (.inr ⟨"c", "d", by decide, by decide, by decide, fun _ hc
  => ne_zero_of_ne (hc _ (List.mem_of_getElem? (i := 7) rfl)), rfl, rfl⟩)) (by decide) (fun _ hc =>
  (hc _ (List.mem_of_getElem? (i := 2) rfl)).2)
    fun env hc q v y w r => .mul_right (.root_one K r (.pow (.fn _ (.cons (.var_linear' K r
    (ne_zero_of_ne (hc _ (List.mem_of_getElem? (i := 7) rfl)))) .nil)) (.var rfl) (by decide)))
    (.pow (.app2 _ (.var rfl) (.app2 _ (.var rfl) (.root_base_pow K r))) (.var rfl) (by decide))

theorem rule53_v2fractional_real : CRule.HoldsFX rule53.heads rule53 .real :=
  ⟨by simp [Supported, rule53.heads, Heads.polyQ, Heads.denominator], fun E hE => rule53_substF (PowerCalc.realWith E)
    (Toolkit.PowerAlg.realWith E) (PowerRoot.realWith E)
    (hE Heads.denominator (by simp [rule53.heads]) _ rfl)⟩

theorem rule53_v2fractional_complex : CRule.HoldsFX rule53.heads rule53 .complex :=
  ⟨by simp [Supported, rule53.heads, Heads.polyQ, Heads.denominator], fun E hE => rule53_substF (PowerCalc.complexWith E)
    (Toolkit.PowerAlg.complexWith E) (PowerRoot.complexWith E)
    (hE Heads.denominator (by simp [rule53.heads]) _ rfl)⟩

end

end OSR.Rubi.S1_1_3_7
