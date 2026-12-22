module

public import OSR.Calculus
public import OSR.Expr
public import OSR.Registry
public import OSR.Rubi.C9.S9_3.Stated4
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.LiteralSubstitution
public import OSR.Toolkit.CarriedIntegrand
public import OSR.Toolkit.PolyLog
public import OSR.Toolkit.RootSubstitution

@[expose] public section
noncomputable section

/-! # Rubi section 9.3: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S9_3

/-! Rules that only undo a linear substitution. -/

section

open OSR OSR.Calculus OSR.FractionalPower

theorem rule52_v2fractional_real : CRule.HoldsFX rule52.heads rule52 .real :=
  ⟨by simp [Supported, rule52.heads], fun E _ =>
    antiderivSubstHoldsF_linear (PowerCalc.realWith E) "a" "b" rfl rfl (List.mem_of_getElem? (i := 0) rfl)⟩

theorem rule52_v2fractional_complex : CRule.HoldsFX rule52.heads rule52 .complex :=
  ⟨by simp [Supported, rule52.heads], fun E _ =>
    antiderivSubstHoldsF_linear (PowerCalc.complexWith E) "a" "b" rfl rfl (List.mem_of_getElem? (i := 0) rfl)⟩

end

/-! Rules whose substitution is `y = x ^ n`. -/

section

open OSR OSR.Calculus OSR.FractionalPower

theorem rule54_substF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (K : PowerCalc I P)
    (A : PowerAlg I P) : AntiderivSubstHoldsF I P rule54.x rule54.conditions rule54.body rule54.result
      rule54.integrals rule54.substs :=
  antiderivSubstHoldsF_power K A "k" (by decide) (fun _ hc => K.ne_zero_of_div (hc _
  (List.mem_of_getElem? (i := 4) rfl)))
    fun env hc hn v hv => .swap (.fn _ (.cons .power_self .nil)) (.power K A hv (hc _
    (List.mem_of_getElem? (i := 4) rfl)) hn)

theorem rule54_v2fractional_real : CRule.HoldsFX rule54.heads rule54 .real :=
  ⟨by simp [Supported, rule54.heads], fun E _ =>
    rule54_substF (PowerCalc.realWith E) (Toolkit.PowerAlg.realWith E)⟩

theorem rule54_v2fractional_complex : CRule.HoldsFX rule54.heads rule54 .complex :=
  ⟨by simp [Supported, rule54.heads], fun E _ =>
    rule54_substF (PowerCalc.complexWith E) (Toolkit.PowerAlg.complexWith E)⟩

end

/-! Rules whose substitution is `y = u ^ (1/k)`, `k` the denominator of an exponent. -/

section

open OSR OSR.Calculus OSR.FractionalPower

theorem rule55_substF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (K : PowerCalc I P)
    (A : PowerAlg I P) (L : PowerRoot P) (D : ReadsDenominator I) :
    AntiderivSubstHoldsF I P rule55.x rule55.conditions rule55.body rule55.result
      rule55.integrals rule55.substs :=
  antiderivSubstHoldsF_root K A D (.inl ⟨rfl, rfl⟩) (by decide) (fun _ hc => (hc _
  (List.mem_of_getElem? (i := 0) rfl)).2)
    fun env hc q v y w r => .mul_right (.root_pow K r) (.fn _ (.cons (.root_var K r) .nil))

theorem rule55_v2fractional_real : CRule.HoldsFX rule55.heads rule55 .real :=
  ⟨by simp [Supported, rule55.heads, Heads.denominator], fun E hE => rule55_substF (PowerCalc.realWith E)
    (Toolkit.PowerAlg.realWith E) (PowerRoot.realWith E)
    (hE Heads.denominator (by simp [rule55.heads]) _ rfl)⟩

theorem rule55_v2fractional_complex : CRule.HoldsFX rule55.heads rule55 .complex :=
  ⟨by simp [Supported, rule55.heads, Heads.denominator], fun E hE => rule55_substF (PowerCalc.complexWith E)
    (Toolkit.PowerAlg.complexWith E) (PowerRoot.complexWith E)
    (hE Heads.denominator (by simp [rule55.heads]) _ rfl)⟩

end

end OSR.Rubi.S9_3
