module

public import Mathlib.Analysis.Real.Pi.Bounds
public import OSR.Calculus
public import OSR.IntegrationFindings
public import OSR.Interp
public import OSR.Registry
public import OSR.Rewrite
public import OSR.Rubi.C1.S1_1_4_2.Stated
public import OSR.Rule
public import OSR.SymDeriv
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.ComplexSquareRoots
public import OSR.Toolkit.Statements
public import OSR.Toolkit.CarriedIntegrand
public import OSR.Toolkit.PowerSuccSubstitution

@[expose] public section
noncomputable section

/-! # Rubi section 1.1.4.2: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S1_1_4_2

section
open OSR OSR.Calculus OSR.SymDeriv Filter Topology

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

end

/-! Rules whose substitution is `y = x ^ n`. -/

section

open OSR OSR.Calculus OSR.FractionalPower

theorem rule1_substF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (K : PowerCalc I P)
    (A : PowerAlg I P) : AntiderivSubstHoldsF I P rule1.x rule1.conditions rule1.body rule1.result
      rule1.integrals rule1.substs :=
  antiderivSubstHoldsF_power K A "n" (by decide) (fun _ hc => ne_zero_of_ne (hc _
  (List.mem_of_getElem? (i := 8) rfl)))
    fun env hc hn v hv => .factor_mul (fun _ => power_factor (hc _ (List.mem_of_getElem? (i := 3)
    rfl))) (.pow (.app2 _ (.app2 _ (.var rfl) (.power_div K A hv (hc _ (List.mem_of_getElem? (i :=
    2) rfl)) hn)) (.app2 _ (.var rfl) .power_self)) (.var rfl) (by decide))

theorem rule1_fractional_real : CRule.HoldsF rule1 .real :=
  rule1_substF PowerCalc.real PowerAlg.real

theorem rule1_fractional_complex : CRule.HoldsF rule1 .complex :=
  rule1_substF PowerCalc.complex PowerAlg.complex

theorem rule6_substF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (K : PowerCalc I P)
    (A : PowerAlg I P) : AntiderivSubstHoldsF I P rule6.x rule6.conditions rule6.body rule6.result
      rule6.integrals rule6.substs :=
  antiderivSubstHoldsF_power K A "n" (by decide) (fun _ hc => ne_zero_of_ne (hc _
  (List.mem_of_getElem? (i := 9) rfl)))
    fun env hc hn v hv => .mul_right (.power K A hv (hc _ (List.mem_of_getElem? (i := 3) rfl)) hn)
    (.pow (.app2 _ (.app2 _ (.var rfl) (.power_div K A hv (hc _ (List.mem_of_getElem? (i := 2)
    rfl)) hn)) (.app2 _ (.var rfl) .power_self)) (.var rfl) (by decide))

theorem rule6_fractional_real : CRule.HoldsF rule6 .real :=
  rule6_substF PowerCalc.real PowerAlg.real

theorem rule6_fractional_complex : CRule.HoldsF rule6 .complex :=
  rule6_substF PowerCalc.complex PowerAlg.complex

end

/-! Rules whose substitution is `y = x ^ (m + 1)`. -/

section

open OSR OSR.Calculus OSR.FractionalPower

theorem rule14_substF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (K : PowerCalc I P)
    (A : PowerAlg I P) : AntiderivSubstHoldsF I P rule14.x rule14.conditions rule14.body rule14.result
      rule14.integrals rule14.substs :=
  antiderivSubstHoldsF_power_succ K A "m" (by decide) (fun _ hc => ne_neg_one (hc _
  (List.mem_of_getElem? (i := 3) rfl)))
    fun env hc v hv => .factor_mul (fun _ => eval_power_self) (.pow (.app2 _ (.app2 _ (.var rfl)
    (.power_over K A hv (K.succ_ratio (K.int_over_succ (hc _ (List.mem_of_getElem? (i := 4) rfl)))
    (hc _ (List.mem_of_getElem? (i := 2) rfl))) trivial rfl)) (.app2 _ (.var rfl) (.power_over K A
    hv (K.int_over_succ (hc _ (List.mem_of_getElem? (i := 4) rfl))) trivial rfl))) (.var rfl) (by
    decide))

theorem rule14_fractional_real : CRule.HoldsF rule14 .real :=
  rule14_substF PowerCalc.real PowerAlg.real

theorem rule14_fractional_complex : CRule.HoldsF rule14 .complex :=
  rule14_substF PowerCalc.complex PowerAlg.complex

end

end OSR.Rubi.S1_1_4_2
