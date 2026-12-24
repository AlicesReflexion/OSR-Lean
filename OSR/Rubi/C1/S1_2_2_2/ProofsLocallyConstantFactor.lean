module

public import OSR.Rubi.C1.S1_2_2_2.Stated2
public import OSR.Toolkit.LocallyConstantSquares

@[expose] public section

/-!
# Rubi section 1.2.2.2: a locally constant factor taken out of the integral

The factor has the logarithmic derivative 0 (`Laws.slope_rule`).
-/

namespace OSR.Rubi.S1_2_2_2

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

theorem listRule6_holdsF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P) :
    AntiderivRecHoldsF I P "x" listRule6.conditions listRule6.body listRule6.result
      listRule6.integrals := by
  refine L.slope_rule _ (by rfl) (by decide) fun env hc x hN => ?_
  have hF := hN.self_of_nhds
  slope_values [listRule6] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m, env "p" = p at *
  generalize I.ext.fn "k" [p] = K at *
  have e : c * ((a + (b * (x) ^ 2)) + (c * (x) ^ 4)) = (((b * (2)⁻¹) + (c * (x) ^ 2))) ^ 2 := by
      grind
  obtain ⟨u0, w0, h1, h2, h3, h4, h5⟩ := L.square_factor (p := p) (K := K) (by grind) (by
    obtain ⟨_, ⟨n, h⟩, hr⟩ := hc
    exact ⟨2 * n + 1, by push_cast; grind⟩) (by grind) (by grind) e
  refine ⟨by grind, by grind, by grind, by grind⟩

theorem listRule6_v2fractional_real : CRule.HoldsFX listRule6.heads listRule6 .real :=
  ⟨by simp [Supported, listRule6.heads], fun E _ => listRule6_holdsF (Laws.realWith E)⟩

theorem listRule6_v2fractional_complex : CRule.HoldsFX listRule6.heads listRule6 .complex :=
  ⟨by simp [Supported, listRule6.heads], fun E _ => listRule6_holdsF (Laws.complexWith E)⟩

end OSR.Rubi.S1_2_2_2
