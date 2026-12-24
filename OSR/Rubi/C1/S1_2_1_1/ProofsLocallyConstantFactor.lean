module

public import OSR.Rubi.C1.S1_2_1_1.Stated
public import OSR.Toolkit.LocallyConstantSquares

@[expose] public section

/-!
# Rubi section 1.2.1.1: a locally constant factor taken out of the integral

The factor has the logarithmic derivative 0 (`Laws.slope_rule`).
-/

namespace OSR.Rubi.S1_2_1_1

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

theorem listRule2_holdsF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P) :
    AntiderivRecHoldsF I P "x" listRule2.conditions listRule2.body listRule2.result
      listRule2.integrals := by
  refine L.slope_rule _ (by rfl) (by decide) fun env hc x hN => ?_
  have hF := hN.self_of_nhds
  slope_values [listRule2] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c at *
  have e : c * (a + b * x + c * x ^ 2) = (b * 2⁻¹ + c * x) ^ 2 := by grind
  have u0 := L.of_root_ne hF.1 hF.2
  have w0 : b * 2⁻¹ + c * x ≠ 0 := by grind
  refine ⟨by grind, by grind, by grind, by grind⟩

theorem listRule2_fractional_real : listRule2.HoldsF .real :=
  listRule2_holdsF (Laws.real)

theorem listRule2_fractional_complex : listRule2.HoldsF .complex :=
  listRule2_holdsF (Laws.complex)

end OSR.Rubi.S1_2_1_1
