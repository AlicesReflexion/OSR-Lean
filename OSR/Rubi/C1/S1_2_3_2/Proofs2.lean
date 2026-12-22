module

public import OSR.FractionalPower.RealCounterexample
public import OSR.FractionalPower.Semantics
public import OSR.Registry
public import OSR.Rubi.C1.S1_2_3_2.Stated
public import OSR.Rubi.Stated.Common
public import OSR.Toolkit.MathlibImports
public import OSRTest.Calculus
public import OSR.Toolkit.CarriedIntegrand
public import OSR.Toolkit.AffineSubstitution
public import OSR.Toolkit.PowerSuccSubstitution

@[expose] public section
noncomputable section

/-! # Rubi section 1.2.3.2: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S1_2_3_2

section
open OSR OSR.Calculus OSR.FractionalPower RealCounterexample

end

/-! Rules whose substitution is `y = x ^ n`. -/

section

open OSR OSR.Calculus OSR.FractionalPower

theorem listRule6_substF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (K : PowerCalc I P)
    (A : PowerAlg I P) : AntiderivSubstHoldsF I P listRule6.x listRule6.conditions listRule6.body listRule6.result
      listRule6.integrals listRule6.substs :=
  antiderivSubstHoldsF_power K A "n" (by decide) (fun _ hc => ne_zero_of_ne (hc _
  (List.mem_of_getElem? (i := 6) rfl)))
    fun env hc hn v hv => .mul_right (.power K A hv (hc _ (List.mem_of_getElem? (i := 2) rfl)) hn)
    (.pow (.app2 _ (.app2 _ (.var rfl) (.app2 _ (.var rfl) .power_self)) (.app2 _ (.var rfl)
    (.power_two K A hv (hc _ (List.mem_of_getElem? (i := 0) rfl))))) (.var rfl) (by decide))

theorem listRule6_fractional_real : CRule.HoldsF listRule6 .real :=
  listRule6_substF PowerCalc.real PowerAlg.real

theorem listRule6_fractional_complex : CRule.HoldsF listRule6 .complex :=
  listRule6_substF PowerCalc.complex PowerAlg.complex

end

/-! Rules whose substitution is `y = a + b x`. -/

section

open OSR OSR.Calculus OSR.FractionalPower

theorem rule41_substF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (K : PowerCalc I P)
    (A : PowerAlg I P) : AntiderivSubstHoldsF I P rule41.x rule41.conditions rule41.body rule41.result
      rule41.integrals rule41.substs :=
  antiderivSubstHoldsF_affine_pow K "v0" "v1" "m" (fun _ hc => ne_zero_of_ne (hc _
  (List.mem_of_getElem? (i := 3) rfl))) (fun _ hc => hc _ (List.mem_of_getElem? (i := 1) rfl))
    fun env hc hb v => .mul_right (.var_pow K hb (hc _ (List.mem_of_getElem? (i := 1) rfl))) (.pow
    (.app2 _ (.app2 _ (.var rfl) (.app2 _ (.var rfl) (.pow .linear_self (.var rfl) (by decide))))
    (.app2 _ (.var rfl) (.pow .linear_self (.of_eq (hc _ (List.mem_of_getElem? (i := 0) rfl)) (by
    decide) rfl (by simp [DefinedF]) (by simp [evalF, show rule41.x = "x" from rfl])) (by
    decide)))) (.var rfl) (by decide))

theorem rule41_fractional_real : CRule.HoldsF rule41 .real :=
  rule41_substF PowerCalc.real PowerAlg.real

theorem rule41_fractional_complex : CRule.HoldsF rule41 .complex :=
  rule41_substF PowerCalc.complex PowerAlg.complex

end

/-! Rules whose substitution is `y = x ^ (m + 1)`. -/

section

open OSR OSR.Calculus OSR.FractionalPower

theorem rule32_substF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (K : PowerCalc I P)
    (A : PowerAlg I P) : AntiderivSubstHoldsF I P rule32.x rule32.conditions rule32.body rule32.result
      rule32.integrals rule32.substs :=
  antiderivSubstHoldsF_power_succ K A "m" (by decide) (fun _ hc => (K.int_over_succ (hc _
  (List.mem_of_getElem? (i := 2) rfl))).1)
    fun env hc v hv => .factor_mul (fun _ => eval_power_self) (.pow (.app2 _ (.app2 _ (.var rfl)
    (.app2 _ (.var rfl) (.power_over K A hv (K.int_over_succ (hc _ (List.mem_of_getElem? (i := 2)
    rfl))) trivial rfl))) (.app2 _ (.var rfl) (.power_over K A hv (K.succ_two (K.int_over_succ (hc
    _ (List.mem_of_getElem? (i := 2) rfl))) (hc _ (List.mem_of_getElem? (i := 0) rfl))) ⟨trivial,
    trivial⟩ (K.eval_two (hc _ (List.mem_of_getElem? (i := 0) rfl)))))) (.var rfl) (by decide))

theorem rule32_fractional_real : CRule.HoldsF rule32 .real :=
  rule32_substF PowerCalc.real PowerAlg.real

theorem rule32_fractional_complex : CRule.HoldsF rule32 .complex :=
  rule32_substF PowerCalc.complex PowerAlg.complex

end

end OSR.Rubi.S1_2_3_2
