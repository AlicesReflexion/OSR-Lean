module

public import OSR.Calculus
public import OSR.Expr
public import OSR.Registry
public import OSR.Rubi.C1.S1_1_1_3.Stated2
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.PolyLog
public import OSR.Toolkit.RootSubstitution

@[expose] public section
noncomputable section

/-! # Rubi section 1.1.1.3: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S1_1_1_3

/-! Rules whose substitution is `y = u ^ (1/k)`, `k` the denominator of an exponent. -/

section

open OSR OSR.Calculus OSR.FractionalPower

theorem rule71_substF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (K : PowerCalc I P)
    (A : PowerAlg I P) (L : PowerRoot P) (D : ReadsDenominator I) :
    AntiderivSubstHoldsF I P rule71.x rule71.conditions rule71.body rule71.result
      rule71.integrals rule71.substs :=
  antiderivSubstHoldsF_root K A D (.inr (.inl ⟨"b", by decide, by decide, fun _ hc => ne_zero_of_ne
  (hc _ (List.mem_of_getElem? (i := 3) rfl)), rfl, rfl⟩)) (by decide) (fun _ hc => (hc _
  (List.mem_of_getElem? (i := 0) rfl)).2)
    fun env hc q v y w r => .mul_right (.mul_right (.root_pow K r) (.pow (.root_scaled K r
    (ne_zero_of_ne (hc _ (List.mem_of_getElem? (i := 3) rfl)))) (.var rfl) (by decide))) (.pow
    (.root_scaled K r (ne_zero_of_ne (hc _ (List.mem_of_getElem? (i := 3) rfl)))) (.var rfl) (by
    decide))

theorem rule71_v2fractional_real : CRule.HoldsFX rule71.heads rule71 .real :=
  ⟨by simp [Supported, rule71.heads, Heads.denominator], fun E hE => rule71_substF (PowerCalc.realWith E)
    (Toolkit.PowerAlg.realWith E) (PowerRoot.realWith E)
    (hE Heads.denominator (by simp [rule71.heads]) _ rfl)⟩

theorem rule71_v2fractional_complex : CRule.HoldsFX rule71.heads rule71 .complex :=
  ⟨by simp [Supported, rule71.heads, Heads.denominator], fun E hE => rule71_substF (PowerCalc.complexWith E)
    (Toolkit.PowerAlg.complexWith E) (PowerRoot.complexWith E)
    (hE Heads.denominator (by simp [rule71.heads]) _ rfl)⟩

theorem rule72_substF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (K : PowerCalc I P)
    (A : PowerAlg I P) (L : PowerRoot P) (D : ReadsDenominator I) :
    AntiderivSubstHoldsF I P rule72.x rule72.conditions rule72.body rule72.result
      rule72.integrals rule72.substs :=
  antiderivSubstHoldsF_root K A D (.inr (.inr ⟨"a", "b", by decide, by decide, by decide, fun _ hc
  => ne_zero_of_ne (hc _ (List.mem_of_getElem? (i := 5) rfl)), rfl, rfl⟩)) (by decide) (fun _ hc =>
  (hc _ (List.mem_of_getElem? (i := 0) rfl)).2)
    fun env hc q v y w r => .mul_right (.mul_right (.root_pow K r) (.pow (.root_linear K r
    (ne_zero_of_ne (hc _ (List.mem_of_getElem? (i := 5) rfl)))) (.var rfl) (by decide))) (.pow
    (.root_linear K r (ne_zero_of_ne (hc _ (List.mem_of_getElem? (i := 5) rfl)))) (.var rfl) (by
    decide))

theorem rule72_v2fractional_real : CRule.HoldsFX rule72.heads rule72 .real :=
  ⟨by simp [Supported, rule72.heads, Heads.denominator], fun E hE => rule72_substF (PowerCalc.realWith E)
    (Toolkit.PowerAlg.realWith E) (PowerRoot.realWith E)
    (hE Heads.denominator (by simp [rule72.heads]) _ rfl)⟩

theorem rule72_v2fractional_complex : CRule.HoldsFX rule72.heads rule72 .complex :=
  ⟨by simp [Supported, rule72.heads, Heads.denominator], fun E hE => rule72_substF (PowerCalc.complexWith E)
    (Toolkit.PowerAlg.complexWith E) (PowerRoot.complexWith E)
    (hE Heads.denominator (by simp [rule72.heads]) _ rfl)⟩

theorem listRule73_substF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (K : PowerCalc I P)
    (A : PowerAlg I P) (L : PowerRoot P) (D : ReadsDenominator I) :
    AntiderivSubstHoldsF I P listRule73.x listRule73.conditions listRule73.body listRule73.result
      listRule73.integrals listRule73.substs :=
  antiderivSubstHoldsF_root K A D (.inr (.inl ⟨"e", by decide, by decide, fun _ hc => ne_zero_of_ne
  (hc _ (List.mem_of_getElem? (i := 4) rfl)), rfl, rfl⟩)) (by decide) (fun _ hc => (hc _
  (List.mem_of_getElem? (i := 1) rfl)).2)
    fun env hc q v y w r => .mul_right (.mul_right (.root_pow K r) (.pow (.root_scaled K r
    (ne_zero_of_ne (hc _ (List.mem_of_getElem? (i := 4) rfl)))) (.var rfl) (by decide))) (.pow
    (.root_scaled K r (ne_zero_of_ne (hc _ (List.mem_of_getElem? (i := 4) rfl)))) (.var rfl) (by
    decide))

theorem listRule73_v2fractional_real : CRule.HoldsFX listRule73.heads listRule73 .real :=
  ⟨by simp [Supported, listRule73.heads, Heads.denominator], fun E hE => listRule73_substF (PowerCalc.realWith E)
    (Toolkit.PowerAlg.realWith E) (PowerRoot.realWith E)
    (hE Heads.denominator (by simp [listRule73.heads]) _ rfl)⟩

theorem listRule73_v2fractional_complex : CRule.HoldsFX listRule73.heads listRule73 .complex :=
  ⟨by simp [Supported, listRule73.heads, Heads.denominator], fun E hE => listRule73_substF (PowerCalc.complexWith E)
    (Toolkit.PowerAlg.complexWith E) (PowerRoot.complexWith E)
    (hE Heads.denominator (by simp [listRule73.heads]) _ rfl)⟩

end

end OSR.Rubi.S1_1_1_3
