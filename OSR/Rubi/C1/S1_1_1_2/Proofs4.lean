module

public import OSR.Calculus
public import OSR.Expr
public import OSR.Registry
public import OSR.Rubi.C1.S1_1_1_2.Stated2
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.PolyLog
public import OSR.Toolkit.RootSubstitution

@[expose] public section
noncomputable section

/-! # Rubi section 1.1.1.2: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S1_1_1_2

/-! Rules whose substitution is `y = u ^ (1/k)`, `k` the denominator of an exponent. -/

section

open OSR OSR.Calculus OSR.FractionalPower

theorem rule43_substF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (K : PowerCalc I P)
    (A : PowerAlg I P) (L : PowerRoot P) (D : ReadsDenominator I) :
    AntiderivSubstHoldsF I P rule43.x rule43.conditions rule43.body rule43.result
      rule43.integrals rule43.substs :=
  antiderivSubstHoldsF_root K A D (.inr (.inr ⟨"a", "b", by decide, by decide, by decide, fun _ hc
  => ne_zero_of_ne (hc _ (List.mem_of_getElem? (i := 5) rfl)), rfl, rfl⟩)) (by decide) (fun _ hc =>
  D.rat (hc _ (List.mem_of_getElem? (i := 4) rfl)).1)
    fun env hc q v y w r => .mul_right (.root_pow K r) (.pow (.root_linear K r (ne_zero_of_ne (hc _
    (List.mem_of_getElem? (i := 5) rfl)))) (.var rfl) (by decide))

theorem rule43_v2fractional_real : CRule.HoldsFX rule43.heads rule43 .real :=
  ⟨by simp [Supported, rule43.heads, Heads.denominator], fun E hE => rule43_substF (PowerCalc.realWith E)
    (Toolkit.PowerAlg.realWith E) (PowerRoot.realWith E)
    (hE Heads.denominator (by simp [rule43.heads]) _ rfl)⟩

theorem rule43_v2fractional_complex : CRule.HoldsFX rule43.heads rule43 .complex :=
  ⟨by simp [Supported, rule43.heads, Heads.denominator], fun E hE => rule43_substF (PowerCalc.complexWith E)
    (Toolkit.PowerAlg.complexWith E) (PowerRoot.complexWith E)
    (hE Heads.denominator (by simp [rule43.heads]) _ rfl)⟩

theorem listRule40_substF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (K : PowerCalc I P)
    (A : PowerAlg I P) (L : PowerRoot P) (D : ReadsDenominator I) :
    AntiderivSubstHoldsF I P listRule40.x listRule40.conditions listRule40.body listRule40.result
      listRule40.integrals listRule40.substs :=
  antiderivSubstHoldsF_root K A D (.inr (.inr ⟨"a", "b", by decide, by decide, by decide, fun _ hc
  => ne_zero_of_ne (hc _ (List.mem_of_getElem? (i := 6) rfl)), rfl, rfl⟩)) (by decide) (fun _ hc =>
  D.rat (hc _ (List.mem_of_getElem? (i := 5) rfl)).1)
    fun env hc q v y w r => .mul_right (.root_pow K r) (.pow (.root_linear K r (ne_zero_of_ne (hc _
    (List.mem_of_getElem? (i := 6) rfl)))) (.var rfl) (by decide))

theorem listRule40_v2fractional_real : CRule.HoldsFX listRule40.heads listRule40 .real :=
  ⟨by simp [Supported, listRule40.heads, Heads.denominator], fun E hE => listRule40_substF (PowerCalc.realWith E)
    (Toolkit.PowerAlg.realWith E) (PowerRoot.realWith E)
    (hE Heads.denominator (by simp [listRule40.heads]) _ rfl)⟩

theorem listRule40_v2fractional_complex : CRule.HoldsFX listRule40.heads listRule40 .complex :=
  ⟨by simp [Supported, listRule40.heads, Heads.denominator], fun E hE => listRule40_substF (PowerCalc.complexWith E)
    (Toolkit.PowerAlg.complexWith E) (PowerRoot.complexWith E)
    (hE Heads.denominator (by simp [listRule40.heads]) _ rfl)⟩

end

end OSR.Rubi.S1_1_1_2
