module

public import OSR.Rubi.C1.S1_1_4_3.Stated
public import OSR.Toolkit.CarriedIntegrand

@[expose] public section
noncomputable section

/-! # Rubi section 1.1.4.3: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S1_1_4_3

/-! Rules whose substitution is `y = x ^ n`. -/

section

open OSR OSR.Calculus OSR.FractionalPower

theorem rule1_substF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (K : PowerCalc I P)
    (A : PowerAlg I P) : AntiderivSubstHoldsF I P rule1.x rule1.conditions rule1.body rule1.result
      rule1.integrals rule1.substs :=
  antiderivSubstHoldsF_power K A "n" (by decide) (fun _ hc => ne_zero_of_ne (hc _
  (List.mem_of_getElem? (i := 13) rfl)))
    fun env hc hn v hv => .mul_right (.mul_right (.power K A hv (hc _ (List.mem_of_getElem? (i :=
    4) rfl)) hn) (.pow (.app2 _ (.app2 _ (.var rfl) (.power_div K A hv (hc _ (List.mem_of_getElem?
    (i := 2) rfl)) hn)) (.app2 _ (.var rfl) (.power_div K A hv (hc _ (List.mem_of_getElem? (i := 3)
    rfl)) hn))) (.var rfl) (by decide))) (.pow (.app2 _ (.var rfl) (.app2 _ (.var rfl)
    .power_self)) (.var rfl) (by decide))

theorem rule1_fractional_real : CRule.HoldsF rule1 .real :=
  rule1_substF PowerCalc.real PowerAlg.real

theorem rule1_fractional_complex : CRule.HoldsF rule1 .complex :=
  rule1_substF PowerCalc.complex PowerAlg.complex

end

end OSR.Rubi.S1_1_4_3
