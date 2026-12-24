module

public import OSR.Calculus
public import OSR.Expr
public import OSR.Registry
public import OSR.Rubi.C7.S7_3_1.Stated2
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.RootSubstitution
public import OSR.Toolkit.LawsWithHeads

@[expose] public section
noncomputable section

/-! # Rubi section 7.3.1: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S7_3_1

/-! Rules whose substitution is `y = u ^ (1/k)`, `k` the denominator of an exponent. -/

section

open OSR OSR.Calculus OSR.FractionalPower

theorem rule7_substF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (K : PowerCalc I P)
    (A : PowerAlg I P) (L : PowerRoot P) (D : ReadsDenominator I) :
    AntiderivSubstHoldsF I P rule7.x rule7.conditions rule7.body rule7.result
      rule7.integrals rule7.substs :=
  antiderivSubstHoldsF_root K A D (.inl ⟨rfl, rfl⟩) (by decide) (fun _ hc => (hc _
  (List.mem_of_getElem? (i := 2) rfl)).2)
    fun env hc q v y w r => .root_one K r (.pow (.app2 _ (.var rfl) (.app2 _ (.var rfl) (.app1 _
    (.app2 _ (.var rfl) (.root_pow K r))))) (.var rfl) (by decide))

theorem rule7_v2fractional_real : CRule.HoldsFX rule7.heads rule7 .real :=
  ⟨by simp [Supported, rule7.heads, Heads.denominator], fun E hE => rule7_substF (PowerCalc.realWith E)
    (Toolkit.PowerAlg.realWith E) (PowerRoot.realWith E)
    (hE Heads.denominator (by simp [rule7.heads]) _ rfl)⟩

theorem rule7_v2fractional_complex : CRule.HoldsFX rule7.heads rule7 .complex :=
  ⟨by simp [Supported, rule7.heads, Heads.denominator], fun E hE => rule7_substF (PowerCalc.complexWith E)
    (Toolkit.PowerAlg.complexWith E) (PowerRoot.complexWith E)
    (hE Heads.denominator (by simp [rule7.heads]) _ rfl)⟩

theorem rule8_substF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (K : PowerCalc I P)
    (A : PowerAlg I P) (L : PowerRoot P) (D : ReadsDenominator I) :
    AntiderivSubstHoldsF I P rule8.x rule8.conditions rule8.body rule8.result
      rule8.integrals rule8.substs :=
  antiderivSubstHoldsF_root K A D (.inl ⟨rfl, rfl⟩) (by decide) (fun _ hc => (hc _
  (List.mem_of_getElem? (i := 2) rfl)).2)
    fun env hc q v y w r => .root_one K r (.pow (.app2 _ (.var rfl) (.app2 _ (.var rfl) (.app1 _
    (.pow (.app2 _ (.var rfl) (.root_pow K r)) (.int _) (by decide))))) (.var rfl) (by decide))

theorem rule8_v2fractional_real : CRule.HoldsFX rule8.heads rule8 .real :=
  ⟨by simp [Supported, rule8.heads, Heads.denominator], fun E hE => rule8_substF (PowerCalc.realWith E)
    (Toolkit.PowerAlg.realWith E) (PowerRoot.realWith E)
    (hE Heads.denominator (by simp [rule8.heads]) _ rfl)⟩

theorem rule8_v2fractional_complex : CRule.HoldsFX rule8.heads rule8 .complex :=
  ⟨by simp [Supported, rule8.heads, Heads.denominator], fun E hE => rule8_substF (PowerCalc.complexWith E)
    (Toolkit.PowerAlg.complexWith E) (PowerRoot.complexWith E)
    (hE Heads.denominator (by simp [rule8.heads]) _ rfl)⟩

end

end OSR.Rubi.S7_3_1
