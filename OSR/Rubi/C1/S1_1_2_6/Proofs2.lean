module

public import OSR.Calculus
public import OSR.Expr
public import OSR.Registry
public import OSR.Rubi.C1.S1_1_2_6.Stated2
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.RootSubstitution
public import OSR.Toolkit.LawsWithHeads

@[expose] public section
noncomputable section

/-! # Rubi section 1.1.2.6: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S1_1_2_6

/-! Rules whose substitution is `y = u ^ (1/k)`, `k` the denominator of an exponent. -/

section

open OSR OSR.Calculus OSR.FractionalPower

theorem rule4_substF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (K : PowerCalc I P)
    (A : PowerAlg I P) (L : PowerRoot P) (D : ReadsDenominator I) :
    AntiderivSubstHoldsF I P rule4.x rule4.conditions rule4.body rule4.result
      rule4.integrals rule4.substs :=
  antiderivSubstHoldsF_root K A D (.inr (.inl ⟨"g", by decide, by decide, fun _ hc => ne_zero_of_ne
  (hc _ (List.mem_of_getElem? (i := 2) rfl)), rfl, rfl⟩)) (by decide) (fun _ hc => (hc _
  (List.mem_of_getElem? (i := 0) rfl)).2)
    fun env hc q v y w r => .mul_right (.mul_right (.mul_right (.root_pow K r) (.pow (.app2 _ (.var
    rfl) (.root_lit K r (ne_zero_of_ne (hc _ (List.mem_of_getElem? (i := 2) rfl))))) (.var rfl) (by
    decide))) (.pow (.app2 _ (.var rfl) (.root_lit K r (ne_zero_of_ne (hc _ (List.mem_of_getElem?
    (i := 2) rfl))))) (.var rfl) (by decide))) (.pow (.app2 _ (.var rfl) (.root_lit K r
    (ne_zero_of_ne (hc _ (List.mem_of_getElem? (i := 2) rfl))))) (.var rfl) (by decide))

theorem rule4_v2fractional_real : CRule.HoldsFX rule4.heads rule4 .real :=
  ⟨by simp [Supported, rule4.heads, Heads.denominator], fun E hE => rule4_substF (PowerCalc.realWith E)
    (Toolkit.PowerAlg.realWith E) (PowerRoot.realWith E)
    (hE Heads.denominator (by simp [rule4.heads]) _ rfl)⟩

theorem rule4_v2fractional_complex : CRule.HoldsFX rule4.heads rule4 .complex :=
  ⟨by simp [Supported, rule4.heads, Heads.denominator], fun E hE => rule4_substF (PowerCalc.complexWith E)
    (Toolkit.PowerAlg.complexWith E) (PowerRoot.complexWith E)
    (hE Heads.denominator (by simp [rule4.heads]) _ rfl)⟩

end

end OSR.Rubi.S1_1_2_6
