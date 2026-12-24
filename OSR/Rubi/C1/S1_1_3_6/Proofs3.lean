module

public import OSR.Calculus
public import OSR.Expr
public import OSR.Registry
public import OSR.Rubi.C1.S1_1_3_6.Stated2
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.RootSubstitution
public import OSR.Toolkit.LawsWithHeads

@[expose] public section
noncomputable section

/-! # Rubi section 1.1.3.6: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S1_1_3_6

/-! Rules whose substitution is `y = u ^ (1/k)`, `k` the denominator of an exponent. -/

section

open OSR OSR.Calculus OSR.FractionalPower

theorem rule10_substF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (K : PowerCalc I P)
    (A : PowerAlg I P) (L : PowerRoot P) (D : ReadsDenominator I) :
    AntiderivSubstHoldsF I P rule10.x rule10.conditions rule10.body rule10.result
      rule10.integrals rule10.substs :=
  antiderivSubstHoldsF_root K A D (.inr (.inl ⟨"g", by decide, by decide, fun _ hc => ne_zero_of_ne
  (hc _ (List.mem_of_getElem? (i := 4) rfl)), rfl, rfl⟩)) (by decide) (fun _ hc => (hc _
  (List.mem_of_getElem? (i := 2) rfl)).2)
    fun env hc q v y w r => .mul_right (.mul_right (.mul_right (.root_pow K r) (.pow (.app2 _ (.var
    rfl) (.root_param K r (ne_zero_of_ne (hc _ (List.mem_of_getElem? (i := 4) rfl))) (hc _
    (List.mem_of_getElem? (i := 0) rfl)))) (.var rfl) (by decide))) (.pow (.app2 _ (.var rfl)
    (.root_param K r (ne_zero_of_ne (hc _ (List.mem_of_getElem? (i := 4) rfl))) (hc _
    (List.mem_of_getElem? (i := 0) rfl)))) (.var rfl) (by decide))) (.pow (.app2 _ (.var rfl)
    (.root_param K r (ne_zero_of_ne (hc _ (List.mem_of_getElem? (i := 4) rfl))) (hc _
    (List.mem_of_getElem? (i := 0) rfl)))) (.var rfl) (by decide))

theorem rule10_v2fractional_real : CRule.HoldsFX rule10.heads rule10 .real :=
  ⟨by simp [Supported, rule10.heads, Heads.denominator], fun E hE => rule10_substF (PowerCalc.realWith E)
    (Toolkit.PowerAlg.realWith E) (PowerRoot.realWith E)
    (hE Heads.denominator (by simp [rule10.heads]) _ rfl)⟩

theorem rule10_v2fractional_complex : CRule.HoldsFX rule10.heads rule10 .complex :=
  ⟨by simp [Supported, rule10.heads, Heads.denominator], fun E hE => rule10_substF (PowerCalc.complexWith E)
    (Toolkit.PowerAlg.complexWith E) (PowerRoot.complexWith E)
    (hE Heads.denominator (by simp [rule10.heads]) _ rfl)⟩

theorem rule24_substF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (K : PowerCalc I P)
    (A : PowerAlg I P) (L : PowerRoot P) (D : ReadsDenominator I) :
    AntiderivSubstHoldsF I P rule24.x rule24.conditions rule24.body rule24.result
      rule24.integrals rule24.substs :=
  antiderivSubstHoldsF_root K A D (.inl ⟨rfl, rfl⟩) (by decide) (fun _ hc => (hc _
  (List.mem_of_getElem? (i := 0) rfl)).2)
    fun env hc q v y w r => .mul_right (.mul_right (.mul_right (.root_any K L r) (.pow (.app2 _
    (.var rfl) (.app2 _ (.var rfl) (.root_pow K r))) (.var rfl) (by decide))) (.pow (.app2 _ (.var
    rfl) (.app2 _ (.var rfl) (.root_pow K r))) (.var rfl) (by decide))) (.pow (.app2 _ (.var rfl)
    (.app2 _ (.var rfl) (.root_pow K r))) (.var rfl) (by decide))

theorem rule24_v2fractional_real : CRule.HoldsFX rule24.heads rule24 .real :=
  ⟨by simp [Supported, rule24.heads, Heads.denominator], fun E hE => rule24_substF (PowerCalc.realWith E)
    (Toolkit.PowerAlg.realWith E) (PowerRoot.realWith E)
    (hE Heads.denominator (by simp [rule24.heads]) _ rfl)⟩

theorem rule24_v2fractional_complex : CRule.HoldsFX rule24.heads rule24 .complex :=
  ⟨by simp [Supported, rule24.heads, Heads.denominator], fun E hE => rule24_substF (PowerCalc.complexWith E)
    (Toolkit.PowerAlg.complexWith E) (PowerRoot.complexWith E)
    (hE Heads.denominator (by simp [rule24.heads]) _ rfl)⟩

end

end OSR.Rubi.S1_1_3_6
