module

public import OSR.Calculus
public import OSR.Expr
public import OSR.Registry
public import OSR.Rubi.C1.S1_1_3_1.Stated2
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.PolyLog
public import OSR.Toolkit.RootSubstitution

@[expose] public section
noncomputable section

/-! # Rubi section 1.1.3.1: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S1_1_3_1

/-! Rules whose substitution is `y = u ^ (1/k)`, `k` the denominator of an exponent. -/

section

open OSR OSR.Calculus OSR.FractionalPower

theorem rule37_substF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (K : PowerCalc I P)
    (A : PowerAlg I P) (L : PowerRoot P) (D : ReadsDenominator I) :
    AntiderivSubstHoldsF I P rule37.x rule37.conditions rule37.body rule37.result
      rule37.integrals rule37.substs :=
  antiderivSubstHoldsF_root K A D (.inl ⟨rfl, rfl⟩) (by decide) (fun _ hc => (hc _
  (List.mem_of_getElem? (i := 0) rfl)).2)
    fun env hc q v y w r => .root_one K r (.pow (.app2 _ (.var rfl) (.app2 _ (.var rfl) (.root_pow
    K r))) (.var rfl) (by decide))

theorem rule37_v2fractional_real : CRule.HoldsFX rule37.heads rule37 .real :=
  ⟨by simp [Supported, rule37.heads, Heads.denominator], fun E hE => rule37_substF (PowerCalc.realWith E)
    (Toolkit.PowerAlg.realWith E) (PowerRoot.realWith E)
    (hE Heads.denominator (by simp [rule37.heads]) _ rfl)⟩

theorem rule37_v2fractional_complex : CRule.HoldsFX rule37.heads rule37 .complex :=
  ⟨by simp [Supported, rule37.heads, Heads.denominator], fun E hE => rule37_substF (PowerCalc.complexWith E)
    (Toolkit.PowerAlg.complexWith E) (PowerRoot.complexWith E)
    (hE Heads.denominator (by simp [rule37.heads]) _ rfl)⟩

theorem rule57_substF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (K : PowerCalc I P)
    (A : PowerAlg I P) (L : PowerRoot P) (D : ReadsDenominator I) :
    AntiderivSubstHoldsF I P rule57.x rule57.conditions rule57.body rule57.result
      rule57.integrals rule57.substs :=
  antiderivSubstHoldsF_root K A D (.inl ⟨rfl, rfl⟩) (by decide) (fun _ hc => (hc _
  (List.mem_of_getElem? (i := 0) rfl)).2)
    fun env hc q v y w r => .root_one K r (.pow (.app2 _ (.var rfl) (.app2 _ (.var rfl) (.pow
    (.app2 _ (.var rfl) (.root_pow' K r)) (.var rfl) (by decide)))) (.var rfl) (by decide))

theorem rule57_v2fractional_real : CRule.HoldsFX rule57.heads rule57 .real :=
  ⟨by simp [Supported, rule57.heads, Heads.denominator], fun E hE => rule57_substF (PowerCalc.realWith E)
    (Toolkit.PowerAlg.realWith E) (PowerRoot.realWith E)
    (hE Heads.denominator (by simp [rule57.heads]) _ rfl)⟩

theorem rule57_v2fractional_complex : CRule.HoldsFX rule57.heads rule57 .complex :=
  ⟨by simp [Supported, rule57.heads, Heads.denominator], fun E hE => rule57_substF (PowerCalc.complexWith E)
    (Toolkit.PowerAlg.complexWith E) (PowerRoot.complexWith E)
    (hE Heads.denominator (by simp [rule57.heads]) _ rfl)⟩

theorem listRule66_substF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (K : PowerCalc I P)
    (A : PowerAlg I P) (L : PowerRoot P) (D : ReadsDenominator I) :
    AntiderivSubstHoldsF I P listRule66.x listRule66.conditions listRule66.body listRule66.result
      listRule66.integrals listRule66.substs :=
  antiderivSubstHoldsF_root K A D (.inl ⟨rfl, rfl⟩) (by decide) (fun _ hc => (hc _
  (List.mem_of_getElem? (i := 0) rfl)).2)
    fun env hc q v y w r => .root_one K r (.pow (.app2 _ (.var rfl) (.app2 _ (.var rfl) (.pow
    (.app2 _ (.var rfl) (.root_pow' K r)) (.var rfl) (by decide)))) (.var rfl) (by decide))

theorem listRule66_v2fractional_real : CRule.HoldsFX listRule66.heads listRule66 .real :=
  ⟨by simp [Supported, listRule66.heads, Heads.denominator], fun E hE => listRule66_substF (PowerCalc.realWith E)
    (Toolkit.PowerAlg.realWith E) (PowerRoot.realWith E)
    (hE Heads.denominator (by simp [listRule66.heads]) _ rfl)⟩

theorem listRule66_v2fractional_complex : CRule.HoldsFX listRule66.heads listRule66 .complex :=
  ⟨by simp [Supported, listRule66.heads, Heads.denominator], fun E hE => listRule66_substF (PowerCalc.complexWith E)
    (Toolkit.PowerAlg.complexWith E) (PowerRoot.complexWith E)
    (hE Heads.denominator (by simp [listRule66.heads]) _ rfl)⟩

end

end OSR.Rubi.S1_1_3_1
