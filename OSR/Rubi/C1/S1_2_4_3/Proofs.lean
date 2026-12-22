module

public import OSR.Rubi.C1.S1_2_4_3.Stated
public import OSR.Toolkit.AffineSubstitution

@[expose] public section
noncomputable section

/-! # Rubi section 1.2.4.3: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S1_2_4_3

/-! Rules whose substitution is `y = a + b x`. -/

section

open OSR OSR.Calculus OSR.FractionalPower

theorem rule12_substF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (K : PowerCalc I P)
    (A : PowerAlg I P) : AntiderivSubstHoldsF I P rule12.x rule12.conditions rule12.body rule12.result
      rule12.integrals rule12.substs :=
  antiderivSubstHoldsF_affine K "u0" "u1" (fun _ hc => ne_zero_of_ne (hc _ (List.mem_of_getElem? (i
  := 3) rfl)))
    fun env hc hb v => .app2 _ (.app2 _ (.var rfl) (.app2 _ (.var rfl) (.pow .linear_self (.of_eq
    (hc _ (List.mem_of_getElem? (i := 0) rfl)) (by decide) rfl (by simp [DefinedF]) (by simp
    [evalF, show rule12.x = "x" from rfl])) (by decide)))) (.pow (.app2 _ (.app2 _ (.app2 _ (.var
    rfl) (.pow .linear_self (.var rfl) (by decide))) (.app2 _ (.var rfl) (.pow .linear_self (.var
    rfl) (by decide)))) (.app2 _ (.var rfl) (.pow .linear_self (.of_eq (hc _ (List.mem_of_getElem?
    (i := 1) rfl)) (by decide) rfl (by simp [DefinedF]) (by simp [evalF, show rule12.x = "x" from
    rfl])) (by decide)))) (.var rfl) (by decide))

theorem rule12_fractional_real : CRule.HoldsF rule12 .real :=
  rule12_substF PowerCalc.real PowerAlg.real

theorem rule12_fractional_complex : CRule.HoldsF rule12 .complex :=
  rule12_substF PowerCalc.complex PowerAlg.complex

end

end OSR.Rubi.S1_2_4_3
