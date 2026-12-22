module

public import OSR.Calculus
public import OSR.Expr
public import OSR.Registry
public import OSR.Rubi.C1.S1_1_3_8.Stated3
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.SubstitutionRule
public import OSR.Toolkit.CarriedIntegrand
public import OSR.Toolkit.PolyLog
public import OSR.Toolkit.PowerSuccSubstitution
public import OSR.Toolkit.RootSubstitution
public import OSR.Toolkit.RootLeaves

@[expose] public section
noncomputable section

/-! # Rubi section 1.1.3.8: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S1_1_3_8

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Rubi.Stated.Common Filter Topology

theorem rule28_v2fractional_real : CRule.HoldsFX rule28.heads rule28 .real :=
  ⟨by simp [Supported, rule28.heads], fun _ _ => antiderivRecHoldsF_self (by decide)⟩

theorem rule28_v2fractional_complex : CRule.HoldsFX rule28.heads rule28 .complex :=
  ⟨by simp [Supported, rule28.heads], fun _ _ => antiderivRecHoldsF_self (by decide)⟩

end

/-! Rules whose substitution is `y = x ^ n`. -/

section

open OSR OSR.Calculus OSR.FractionalPower

theorem rule6_substF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (K : PowerCalc I P)
    (A : PowerAlg I P) : AntiderivSubstHoldsF I P rule6.x rule6.conditions rule6.body rule6.result
      rule6.integrals rule6.substs :=
  antiderivSubstHoldsF_power K A "n" (by decide) (fun _ hc => ne_zero_of_ne (hc _
  (List.mem_of_getElem? (i := 5) rfl)))
    fun env hc hn v hv => .mul_right (.mul_right (.power K A hv (hc _ (List.mem_of_getElem? (i :=
    0) rfl)) hn) (.fn _ (.cons .power_self .nil))) (.pow (.app2 _ (.var rfl) (.app2 _ (.var rfl)
    .power_self)) (.var rfl) (by decide))

theorem rule6_v2fractional_real : CRule.HoldsFX rule6.heads rule6 .real :=
  ⟨by simp [Supported, rule6.heads, Heads.polyQ], fun E _ =>
    rule6_substF (PowerCalc.realWith E) (Toolkit.PowerAlg.realWith E)⟩

theorem rule6_v2fractional_complex : CRule.HoldsFX rule6.heads rule6 .complex :=
  ⟨by simp [Supported, rule6.heads, Heads.polyQ], fun E _ =>
    rule6_substF (PowerCalc.complexWith E) (Toolkit.PowerAlg.complexWith E)⟩

end

/-! Rules whose substitution is `y = x ^ (m + 1)`. -/

section

open OSR OSR.Calculus OSR.FractionalPower

theorem rule4_substF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (K : PowerCalc I P)
    (A : PowerAlg I P) : AntiderivSubstHoldsF I P rule4.x rule4.conditions rule4.body rule4.result
      rule4.integrals rule4.substs :=
  antiderivSubstHoldsF_power_succ K A "m" (by decide) (fun _ hc => ne_neg_one (hc _
  (List.mem_of_getElem? (i := 0) rfl)))
    fun env hc v hv => .mul_right (.factor_mul (fun _ => eval_power_self) (.fn _ (.cons
    .power_succ_self .nil))) (.pow (.app2 _ (.var rfl) (.app2 _ (.var rfl) (.power_over K A hv
    (K.int_over_succ (hc _ (List.mem_of_getElem? (i := 1) rfl))) trivial rfl))) (.var rfl) (by
    decide))

theorem rule4_v2fractional_real : CRule.HoldsFX rule4.heads rule4 .real :=
  ⟨by simp [Supported, rule4.heads, Heads.polyQ], fun E _ =>
    rule4_substF (PowerCalc.realWith E) (Toolkit.PowerAlg.realWith E)⟩

theorem rule4_v2fractional_complex : CRule.HoldsFX rule4.heads rule4 .complex :=
  ⟨by simp [Supported, rule4.heads, Heads.polyQ], fun E _ =>
    rule4_substF (PowerCalc.complexWith E) (Toolkit.PowerAlg.complexWith E)⟩

theorem rule26_substF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (K : PowerCalc I P)
    (A : PowerAlg I P) : AntiderivSubstHoldsF I P rule26.x rule26.conditions rule26.body rule26.result
      rule26.integrals rule26.substs :=
  antiderivSubstHoldsF_power_succ K A "m" (by decide) (fun _ hc => (K.int_over_succ (hc _
  (List.mem_of_getElem? (i := 0) rfl))).1)
    fun env hc v hv => .mul_right (.factor_mul (fun _ => eval_power_self) (.fn _ (.cons
    (.power_over K A hv (K.int_over_succ (hc _ (List.mem_of_getElem? (i := 0) rfl))) trivial rfl)
    .nil))) (.pow (.app2 _ (.var rfl) (.app2 _ (.var rfl) (.power_over K A hv (K.int_over_succ (hc
    _ (List.mem_of_getElem? (i := 0) rfl))) trivial rfl))) (.var rfl) (by decide))

theorem rule26_v2fractional_real : CRule.HoldsFX rule26.heads rule26 .real :=
  ⟨by simp [Supported, rule26.heads, Heads.polyQ], fun E _ =>
    rule26_substF (PowerCalc.realWith E) (Toolkit.PowerAlg.realWith E)⟩

theorem rule26_v2fractional_complex : CRule.HoldsFX rule26.heads rule26 .complex :=
  ⟨by simp [Supported, rule26.heads, Heads.polyQ], fun E _ =>
    rule26_substF (PowerCalc.complexWith E) (Toolkit.PowerAlg.complexWith E)⟩

end

/-! Rules whose substitution is `y = u ^ (1/k)`, `k` the denominator of an exponent. -/

section

open OSR OSR.Calculus OSR.FractionalPower

theorem rule24_substF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (K : PowerCalc I P)
    (A : PowerAlg I P) (L : PowerRoot P) (D : ReadsDenominator I) :
    AntiderivSubstHoldsF I P rule24.x rule24.conditions rule24.body rule24.result
      rule24.integrals rule24.substs :=
  antiderivSubstHoldsF_root K A D (.inl ⟨rfl, rfl⟩) (by decide) (fun _ hc => (hc _
  (List.mem_of_getElem? (i := 1) rfl)).2)
    fun env hc q v y w r => .mul_right (.mul_right (.root_any K L r) (.fn _ (.cons (.root_var K r)
    .nil))) (.pow (.app2 _ (.var rfl) (.app2 _ (.var rfl) (.root_pow K r))) (.var rfl) (by decide))

theorem rule24_v2fractional_real : CRule.HoldsFX rule24.heads rule24 .real :=
  ⟨by simp [Supported, rule24.heads, Heads.polyQ, Heads.denominator], fun E hE => rule24_substF (PowerCalc.realWith E)
    (Toolkit.PowerAlg.realWith E) (PowerRoot.realWith E)
    (hE Heads.denominator (by simp [rule24.heads]) _ rfl)⟩

theorem rule24_v2fractional_complex : CRule.HoldsFX rule24.heads rule24 .complex :=
  ⟨by simp [Supported, rule24.heads, Heads.polyQ, Heads.denominator], fun E hE => rule24_substF (PowerCalc.complexWith E)
    (Toolkit.PowerAlg.complexWith E) (PowerRoot.complexWith E)
    (hE Heads.denominator (by simp [rule24.heads]) _ rfl)⟩

end

/-! Roots of a linear term -/

section

open OSR OSR.Calculus OSR.FractionalPower

theorem rule3_substF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (K : PowerCalc I P)
    (A : PowerAlg I P) (L : PowerRoot P) (D : ReadsDenominator I) :
    AntiderivSubstHoldsF I P rule3.x rule3.conditions rule3.body rule3.result
      rule3.integrals rule3.substs :=
  antiderivSubstHoldsF_root K A D (.inr (.inr ⟨"a", "b", by decide, by decide, by decide, fun _ hc
  => ne_zero_of_ne (hc _ (List.mem_of_getElem? (i := 7) rfl)), rfl, rfl⟩)) (by decide) (fun _ hc =>
  (hc _ (List.mem_of_getElem? (i := 1) rfl)).2)
    fun env hc q v y w r => .root_pow_last K r (.pow (.mul_linear K r (ne_zero_of_ne (hc _
    (List.mem_of_getElem? (i := 7) rfl)))) (.var rfl) (by decide)) (.fn _ (.cons (.var_linear K r
    (ne_zero_of_ne (hc _ (List.mem_of_getElem? (i := 7) rfl)))) .nil))

theorem rule3_v2fractional_real : CRule.HoldsFX rule3.heads rule3 .real :=
  ⟨by simp [Supported, rule3.heads, Heads.polyQ, Heads.denominator], fun E hE => rule3_substF (PowerCalc.realWith E)
    (Toolkit.PowerAlg.realWith E) (PowerRoot.realWith E)
    (hE Heads.denominator (by simp [rule3.heads]) _ rfl)⟩

theorem rule3_v2fractional_complex : CRule.HoldsFX rule3.heads rule3 .complex :=
  ⟨by simp [Supported, rule3.heads, Heads.polyQ, Heads.denominator], fun E hE => rule3_substF (PowerCalc.complexWith E)
    (Toolkit.PowerAlg.complexWith E) (PowerRoot.complexWith E)
    (hE Heads.denominator (by simp [rule3.heads]) _ rfl)⟩

end

end OSR.Rubi.S1_1_3_8
