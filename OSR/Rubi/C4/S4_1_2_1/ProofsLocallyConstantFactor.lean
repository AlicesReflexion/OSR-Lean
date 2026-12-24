module

public import OSR.Rubi.C4.S4_1_2_1.StatedConstantFactor
public import OSR.Toolkit.LocallyConstantSquares
public import OSR.Toolkit.TrigReduction

@[expose] public section

/-!
# Rubi section 4.1.2.1: a locally constant factor taken out of the integral

The factor has the logarithmic derivative 0 (`Laws.slope_rule`).
-/

namespace OSR.Rubi.S4_1_2_1

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

theorem rule4_holdsF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule4.conditions
      (.app2 .add (.app2 .mul (.int 0) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b")
        (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.int (-1))))
        rule4.body) rule4.result rule4.integrals := by
  refine L.slope_rule _ (by rfl) (by decide) fun env hc x hN => ?_
  have hF := hN.self_of_nhds
  slope_values [rule4] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f at *
  obtain ⟨u0, h1, h2, h3⟩ := hF
  have s := L.fn.sq (e + f * x)
  have r1 := L.root_sq _ h1
  have r2 := L.root_sq _ h2
  have k : (a + b * I.sin (e + f * x)) * (c + d * I.sin (e + f * x)) =
      a * c * I.cos (e + f * x) ^ 2 := by grind
  have n1 := L.root_ne h1 u0
  have n2 := L.of_root_ne h2 h3
  have w0 : I.cos (e + f * x) ≠ 0 := by grind
  have l := conjugate_slope (s' := I.cos (e + f * x) * f) (w' := -I.sin (e + f * x) * f)
    (b := b) (d := d) u0 n2 w0 k (by grind)
  refine ⟨by grind, by grind, by grind, ?_⟩
  generalize I.root (a + b * I.sin (e + f * x)) 2 = X1 at *
  generalize I.root (c + d * I.sin (e + f * x)) 2 = X2 at *
  generalize a + b * I.sin (e + f * x) = U at *
  generalize c + d * I.sin (e + f * x) = V at *
  rw [show a * c * I.cos (e + f * x) * (X1 * X2)⁻¹ * (I.cos (e + f * x) * V⁻¹) =
    a * c * I.cos (e + f * x) ^ 2 * (X1 * X2 * V)⁻¹ by field_simp, ← k]
  subst r1
  field_simp
  simp

theorem rule4_v2fractional_real : CRule.HoldsFX rule4.heads rule4 .real :=
  ⟨by simp [Supported, rule4.heads], fun E _ => ⟨excludedIsolatedF_sine_sum (FunCalc.realWith E)
    (by decide) (by decide) (by decide) (by decide)
    fun _ hc => ⟨ne_zero_of_ne (hc _ (List.mem_of_getElem? (i := 3) rfl)),
      ne_zero_of_ne (hc _ (List.mem_of_getElem? (i := 4) rfl))⟩,
    (rule4_holdsF (Laws.realWith E)).away_one _⟩⟩

theorem rule4_v2fractional_complex : CRule.HoldsFX rule4.heads rule4 .complex :=
  ⟨by simp [Supported, rule4.heads], fun E _ => ⟨excludedIsolatedF_sine_sum (FunCalc.complexWith E)
    (by decide) (by decide) (by decide) (by decide)
    fun _ hc => ⟨ne_zero_of_ne (hc _ (List.mem_of_getElem? (i := 3) rfl)),
      ne_zero_of_ne (hc _ (List.mem_of_getElem? (i := 4) rfl))⟩,
    (rule4_holdsF (Laws.complexWith E)).away_one _⟩⟩

end OSR.Rubi.S4_1_2_1
