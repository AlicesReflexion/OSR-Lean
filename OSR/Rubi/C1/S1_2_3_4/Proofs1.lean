module

public import OSR.FractionalPower.RealCounterexample
public import OSR.FractionalPower.Semantics
public import OSR.Registry
public import OSR.Rubi.C1.S1_2_3_4.Stated
public import OSR.Rubi.Stated.Common
public import OSR.Toolkit.MathlibImports
public import OSRTest.Calculus
public import OSR.Toolkit.CarriedIntegrand

@[expose] public section
noncomputable section

/-! # Rubi section 1.2.3.4: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S1_2_3_4

section
open OSR OSR.Calculus OSR.FractionalPower RealCounterexample
local macro "real_near" h:ident : tactic =>
  `(tactic| (obtain ⟨⟨_, _, _⟩, _, _, _, _⟩ := $h
             (repeat' apply And.intro) <;> first
              | nlinarith
              | exact Or.inl (real_root_ne (by nlinarith))
              | exact Or.inl (by nlinarith)
              | positivity))

end

/-! Rules whose substitution is `y = x ^ n`. -/

section

open OSR OSR.Calculus OSR.FractionalPower

theorem rule7_substF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (K : PowerCalc I P)
    (A : PowerAlg I P) : AntiderivSubstHoldsF I P rule7.x rule7.conditions rule7.body rule7.result
      rule7.integrals rule7.substs :=
  antiderivSubstHoldsF_power K A "n" (by decide) (fun _ hc => ne_zero_of_ne (hc _
  (List.mem_of_getElem? (i := 5) rfl)))
    fun env hc hn v hv => .mul_right (.factor_mul (fun _ => power_factor (hc _
    (List.mem_of_getElem? (i := 1) rfl))) (.pow (.app2 _ (.var rfl) (.app2 _ (.var rfl)
    .power_self)) (.var rfl) (by decide))) (.pow (.app2 _ (.app2 _ (.var rfl) (.app2 _ (.var rfl)
    .power_self)) (.app2 _ (.var rfl) (.power_two K A hv (hc _ (List.mem_of_getElem? (i := 0)
    rfl))))) (.var rfl) (by decide))

theorem rule7_fractional_real : CRule.HoldsF rule7 .real :=
  rule7_substF PowerCalc.real PowerAlg.real

theorem rule7_fractional_complex : CRule.HoldsF rule7 .complex :=
  rule7_substF PowerCalc.complex PowerAlg.complex

theorem rule8_substF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (K : PowerCalc I P)
    (A : PowerAlg I P) : AntiderivSubstHoldsF I P rule8.x rule8.conditions rule8.body rule8.result
      rule8.integrals rule8.substs :=
  antiderivSubstHoldsF_power K A "n" (by decide) (fun _ hc => ne_zero_of_ne (hc _
  (List.mem_of_getElem? (i := 5) rfl)))
    fun env hc hn v hv => .mul_right (.factor_mul (fun _ => power_factor (hc _
    (List.mem_of_getElem? (i := 1) rfl))) (.pow (.app2 _ (.var rfl) (.app2 _ (.var rfl)
    .power_self)) (.var rfl) (by decide))) (.pow (.app2 _ (.var rfl) (.app2 _ (.var rfl)
    (.power_two K A hv (hc _ (List.mem_of_getElem? (i := 0) rfl))))) (.var rfl) (by decide))

theorem rule8_fractional_real : CRule.HoldsF rule8 .real :=
  rule8_substF PowerCalc.real PowerAlg.real

theorem rule8_fractional_complex : CRule.HoldsF rule8 .complex :=
  rule8_substF PowerCalc.complex PowerAlg.complex

theorem rule11_substF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (K : PowerCalc I P)
    (A : PowerAlg I P) : AntiderivSubstHoldsF I P rule11.x rule11.conditions rule11.body rule11.result
      rule11.integrals rule11.substs :=
  antiderivSubstHoldsF_power K A "n" (by decide) (fun _ hc => ne_zero_of_ne (hc _
  (List.mem_of_getElem? (i := 5) rfl)))
    fun env hc hn v hv => .mul_right (.mul_right (.power K A hv (hc _ (List.mem_of_getElem? (i :=
    1) rfl)) hn) (.pow (.app2 _ (.var rfl) (.app2 _ (.var rfl) .power_self)) (.var rfl) (by
    decide))) (.pow (.app2 _ (.app2 _ (.var rfl) (.app2 _ (.var rfl) .power_self)) (.app2 _ (.var
    rfl) (.power_two K A hv (hc _ (List.mem_of_getElem? (i := 0) rfl))))) (.var rfl) (by decide))

theorem rule11_fractional_real : CRule.HoldsF rule11 .real :=
  rule11_substF PowerCalc.real PowerAlg.real

theorem rule11_fractional_complex : CRule.HoldsF rule11 .complex :=
  rule11_substF PowerCalc.complex PowerAlg.complex

theorem rule12_substF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (K : PowerCalc I P)
    (A : PowerAlg I P) : AntiderivSubstHoldsF I P rule12.x rule12.conditions rule12.body rule12.result
      rule12.integrals rule12.substs :=
  antiderivSubstHoldsF_power K A "n" (by decide) (fun _ hc => ne_zero_of_ne (hc _
  (List.mem_of_getElem? (i := 5) rfl)))
    fun env hc hn v hv => .mul_right (.mul_right (.power K A hv (hc _ (List.mem_of_getElem? (i :=
    1) rfl)) hn) (.pow (.app2 _ (.var rfl) (.app2 _ (.var rfl) .power_self)) (.var rfl) (by
    decide))) (.pow (.app2 _ (.var rfl) (.app2 _ (.var rfl) (.power_two K A hv (hc _
    (List.mem_of_getElem? (i := 0) rfl))))) (.var rfl) (by decide))

theorem rule12_fractional_real : CRule.HoldsF rule12 .real :=
  rule12_substF PowerCalc.real PowerAlg.real

theorem rule12_fractional_complex : CRule.HoldsF rule12 .complex :=
  rule12_substF PowerCalc.complex PowerAlg.complex

end

end OSR.Rubi.S1_2_3_4
