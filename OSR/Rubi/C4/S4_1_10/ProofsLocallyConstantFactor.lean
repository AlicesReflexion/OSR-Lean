module

public import OSR.Rubi.C4.S4_1_10.Stated2
public import OSR.Toolkit.LocallyConstantSquares
public import OSR.Toolkit.QuarterTurn

@[expose] public section

/-!
# Rubi section 4.1.10: a locally constant factor taken out of the integral

The factor has the logarithmic derivative 0 (`Laws.slope_rule`).
-/

namespace OSR.Rubi.S4_1_10

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

theorem rule24_holdsF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P)
    (Q : QuarterTurn I) :
    AntiderivRecHoldsF I P "x" rule24.conditions rule24.body rule24.result rule24.integrals := by
  refine L.slope_rule _ (by rfl) (by decide) fun env hc x hN => ?_
  have hF := hN.self_of_nhds
  slope_values [rule24] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "m" =
      m, env "n" = n at *
  generalize I.ext.fn "k" [n] = K at *
  obtain ⟨q1, ⟨i, hi⟩, _, _, ⟨_, j, hj⟩, hc⟩ := hc
  obtain ⟨h0, h1⟩ := hF
  have hb : b ≠ 0 := by grind
  have ha : a ≠ 0 := by grind
  obtain ⟨h3, h3'⟩ := Q a b (e + f * x) (e * 2⁻¹ + a * I.pi * (4 * b)⁻¹ + f * x * 2⁻¹) hb
    (by linear_combination q1) (by field_simp; ring)
  have u0 := L.pow.ne_zero _ _ h1
  generalize e * 2⁻¹ + a * I.pi * (4 * b)⁻¹ + f * x * 2⁻¹ = t at *
  generalize e + f * x = r at *
  have w0 : I.sin t ≠ 0 := by grind
  have hw : 2 * n = ((2 * i - 1 : ℤ) : 𝕜) := by push_cast; linear_combination 2 * hi
  have h2 : P.powDefined (I.sin t) (2 * n) := hw ▸ L.pow.int_defined _ _ w0
  have b0 : 2 * a ≠ 0 := by grind
  have a1 := L.pow.pow_int (2 * a) j
  have a3 := L.pow.int_defined (2 * a) j b0
  rw [← hj] at a1 a3
  subst hj
  have d1 := (L.defined_sub_int j).2 h1
  have d2 := (L.defined_two_sub_int j).2 h2
  have a7 := L.alg.ne_zero _ _ d2
  have h4 : (a + b * I.sin r) ^ j = (2 * a) ^ j * (I.sin t ^ j) ^ 2 := by
    rw [h3, mul_zpow, ← zpow_natCast, ← zpow_natCast, zpow_comm]
  have s0 := zpow_ne_zero j w0
  have s1 := zpow_ne_zero j b0
  refine ⟨by grind, by grind, by grind, ?_⟩
  rw [a1, L.pow_sub_int u0, L.pow_two_sub_int w0, h4]
  have b1 := L.alg.ne_zero _ _ h2
  field_simp

theorem rule24_v2fractional_real : CRule.HoldsFX rule24.heads rule24 .real :=
  ⟨by simp [Supported, rule24.heads], fun E _ => rule24_holdsF (Laws.realWith E)
      (QuarterTurn.realWith E)⟩

theorem rule24_v2fractional_complex : CRule.HoldsFX rule24.heads rule24 .complex :=
  ⟨by simp [Supported, rule24.heads], fun E _ => rule24_holdsF (Laws.complexWith E)
      (QuarterTurn.complexWith E)⟩

end OSR.Rubi.S4_1_10
