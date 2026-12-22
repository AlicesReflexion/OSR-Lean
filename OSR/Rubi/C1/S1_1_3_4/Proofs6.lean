module

public import OSR.Calculus
public import OSR.Expr
public import OSR.Registry
public import OSR.Rubi.C1.S1_1_3_4.Stated2
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.PolyLog
public import OSR.Toolkit.RootSubstitution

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

end OSR.Rubi.S1_1_3_4
