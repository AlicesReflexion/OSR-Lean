module

public import OSR.Rubi.C1.S1_1_3_1.Stated
public import OSR.Toolkit.ReciprocalSubstitution

@[expose] public section
noncomputable section

/-! # Rubi section 1.1.3.1: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S1_1_3_1

/-! Rules whose substitution is `y = 1/x`. -/

section

open OSR OSR.Calculus OSR.FractionalPower

theorem listRule40_substF {𝕜 : Type} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜] {I : Interp 𝕜}
    {P : PowerExt I} (K : PowerCalc I P) (A : PowerAlg I P) (R : PowerReciprocal P) :
    AntiderivSubstHoldsF I P listRule40.x listRule40.conditions listRule40.body listRule40.result
      listRule40.integrals listRule40.substs :=
  antiderivSubstHoldsF_reciprocal K (.inr rfl)
    fun env hc v hd => have hv := K.ne_zero_of_occurs "n" (by decide) hd; ⟨hv, .inv_two K hv (.pow
    (.app2 _ (.var rfl) (.app2 _ (.var rfl) (.inv_pow R))) (.var rfl) (by decide))⟩

theorem listRule40_fractional_real : CRule.HoldsF listRule40 .real :=
  listRule40_substF PowerCalc.real PowerAlg.real PowerReciprocal.real

theorem listRule40_fractional_complex : CRule.HoldsF listRule40 .complex :=
  listRule40_substF PowerCalc.complex PowerAlg.complex PowerReciprocal.complex

end

end OSR.Rubi.S1_1_3_1
