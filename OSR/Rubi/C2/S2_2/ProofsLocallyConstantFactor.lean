module

public import OSR.Rubi.C2.S2_2.Stated2
public import OSR.Toolkit.LocallyConstantSquares
public import OSR.Toolkit.ReductionExponent

@[expose] public section

/-!
# Rubi section 2.2: a locally constant factor taken out of the integral

The factor has the logarithmic derivative 0 (`Laws.slope_rule`).
-/

namespace OSR.Rubi.S2_2

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

theorem rule4_holdsF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P)
    (N : NearLaws I P)
    (B : ExpBase I P) :
    AntiderivRecHoldsF I P "x" rule4.conditions rule4.body rule4.result rule4.integrals := by
  refine L.slope_rule _ (by rfl) (by decide) fun env hc x hN => ?_
  have hF := hN.self_of_nhds
  slope_values [rule4] at hc hF ⊢
  have hG : I.lnDefined (env "G") ∧ ∀ p, P.powDefined (env "G") p :=
    B.defined (env "G") (env "j" * env "h") (env "j" * env "i") 0 x (hN.mono fun v hv => by
      slope_values [rule4] at hv
      convert hv.1.2.1 using 1; ring) (.inl (by grind))
  have hB : I.lnDefined (env "F") ∧ ∀ p, P.powDefined (env "F") p :=
    B.defined (env "F") (env "g" * env "e") (env "g" * env "f") 0 x (hN.mono fun v hv => by
      slope_values [rule4] at hv
      convert hv.2.1.1 using 1; ring) (.inl (by grind))
  generalize env "F" = F, env "G" = G, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" =
      e, env "f" = f, env "g" = g, env "h" = h, env "i" = i, env "j" = j, env "k" = k, env "m" = m,
      env "n" = n, env "p" = p, env "q" = q at *
  obtain ⟨⟨h1, h2, h3⟩, ⟨h4, h5⟩, h6⟩ := hF
  have e1 := L.alg.ne_zero _ _ h2
  have e2 := L.alg.ne_zero _ _ h4
  have e3 := L.alg.ne_zero _ _ h5
  refine ⟨by grind, by grind, by grind, by grind⟩

theorem rule4_v2fractional_real : CRule.HoldsFX rule4.heads rule4 .real :=
  ⟨by simp [Supported, rule4.heads], fun E _ => rule4_holdsF (Laws.realWith E) (ExpBase.real E)⟩

theorem rule4_v2fractional_complex : CRule.HoldsFX rule4.heads rule4 .complex :=
  ⟨by simp [Supported, rule4.heads], fun E _ => rule4_holdsF (Laws.complexWith E)
      (ExpBase.complex E)⟩

end OSR.Rubi.S2_2
