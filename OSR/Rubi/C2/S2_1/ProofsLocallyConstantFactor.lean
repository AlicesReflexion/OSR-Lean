module

public import OSR.Rubi.C2.S2_1.Stated
public import OSR.Toolkit.LocallyConstantSquares
public import OSR.Toolkit.ReductionExponent

@[expose] public section

/-!
# Rubi section 2.1: a locally constant factor taken out of the integral

The factor has the logarithmic derivative 0 (`Laws.slope_rule`).
-/

namespace OSR.Rubi.S2_1

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

theorem rule8_holdsF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P)
    (N : NearLaws I P)
    (B : ExpBase I P) :
    AntiderivRecHoldsF I P "x" rule8.conditions rule8.body rule8.result rule8.integrals := by
  refine L.slope_rule _ (by rfl) (by decide) fun env hc x hN => ?_
  have hF := hN.self_of_nhds
  slope_values [rule8] at hc hF ⊢
  have hB : I.lnDefined (env "F") ∧ ∀ p, P.powDefined (env "F") p :=
    B.defined (env "F") (env "g" * env "e") (env "g" * env "f") 0 x (hN.mono fun v hv => by
      slope_values [rule8] at hv
      convert hv.2.1 using 1; ring) (.inl (by grind))
  generalize env "F" = F, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "g" =
      g, env "m" = m, env "n" = n at *
  obtain ⟨h1, h2, h3⟩ := hF
  have e1 := L.alg.ne_zero _ _ h2
  have e2 := L.alg.ne_zero _ _ (hB.2 (g * n * (e + f * x)))
  refine ⟨by grind, by grind, by grind, by grind⟩

theorem rule8_fractional_real : rule8.HoldsF .real :=
  rule8_holdsF (Laws.real) (ExpBase.real .none)

theorem rule8_fractional_complex : rule8.HoldsF .complex :=
  rule8_holdsF (Laws.complex) (ExpBase.complex .none)

end OSR.Rubi.S2_1
