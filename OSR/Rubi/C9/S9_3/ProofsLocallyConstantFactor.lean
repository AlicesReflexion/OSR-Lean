module

public import OSR.Rubi.C9.S9_3.Stated
public import OSR.Toolkit.LocallyConstantSquares

@[expose] public section

/-!
# Rubi section 9.3: a locally constant factor taken out of the integral

The factor has the logarithmic derivative 0 (`Laws.slope_rule`).
-/

namespace OSR.Rubi.S9_3

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

theorem rule66_holdsF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule66.conditions rule66.body rule66.result rule66.integrals := by
  refine L.slope_rule _ (by rfl) (by decide) fun env hc x hN => ?_
  have hF := hN.self_of_nhds
  slope_values [rule66] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "n" = n, env "n2" = n2, env "p" = p, env "u"
      = u at *
  obtain ⟨rfl, _, ⟨k, hk⟩, _⟩ := hc
  obtain ⟨⟨hx, -⟩, hd⟩ := hF
  have hx2 := L.pow_two_mul hx
  have hx3 := L.dom_two_mul hx
  have hx0 := L.pow.ne_zero _ _ hx
  have hx4 := L.pow_sub_one (p := n) hx0
  have hx5 := L.pow_sub_one (p := 2 * n) hx0
  have e : 4 * c * (a + b * P.pow x n + c * P.pow x (2 * n)) = (b + 2 * c * P.pow x n) ^ 2 := by
    grind
  have h4 : (4 : 𝕜) * c ≠ 0 := by grind
  obtain ⟨u0, w0, h1, h2, h3, h5⟩ := L.square_half (p := p) hk h4 hd e
  refine ⟨by grind, by grind, by grind, by grind⟩

theorem rule66_fractional_real : rule66.HoldsF .real :=
  rule66_holdsF (Laws.real)

theorem rule66_fractional_complex : rule66.HoldsF .complex :=
  rule66_holdsF (Laws.complex)

end OSR.Rubi.S9_3
