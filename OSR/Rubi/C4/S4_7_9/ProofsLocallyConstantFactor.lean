module

public import OSR.Rubi.C4.S4_7_9.Stated2
public import OSR.Toolkit.LocallyConstantSquares

@[expose] public section

/-!
# Rubi section 4.7.9: a locally constant factor taken out of the integral

The factor has the logarithmic derivative 0 (`Laws.slope_rule`).
-/

namespace OSR.Rubi.S4_7_9

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

theorem rule90_holdsF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule90.conditions rule90.body rule90.result rule90.integrals := by
  refine L.slope_rule _ (by rfl) (by decide) fun env hc x hN => ?_
  have hF := hN.self_of_nhds
  slope_values [rule90] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "g" =
      g, env "h" = h, env "m" = m, env "n" = n, env "p" = p at *
  generalize I.ext.fn "k" [m] = K at *
  have s := L.fn.sq (e + f * x)
  obtain ⟨q1, q2, _, ⟨n1, hn⟩, ⟨n2, hn2⟩, _, ⟨_, j, hj⟩, hc⟩ := hc
  obtain ⟨⟨hp, h1⟩, h2'⟩ := hF
  have h2 : P.powDefined (c + d * I.sin (e + f * x)) m := by
    have := L.pow.shift_defined _ _ (-n2) h2'
    rwa [show n + ((-n2 : ℤ) : 𝕜) = m by push_cast; grind] at this
  have v0' := L.pow.ne_zero _ _ h2
  have h5 := L.pow.pow_add_int (c + d * I.sin (e + f * x)) m n2 v0'
  rw [show m + (n2 : 𝕜) = n by grind] at h5
  have h6 := L.pow.pow_int (c + d * I.sin (e + f * x)) n2
  have h7 := L.pow.int_defined (c + d * I.sin (e + f * x)) n2 v0'
  rw [← hn2] at h6 h7
  have h3 : (a + b * I.sin (e + f * x)) * (c + d * I.sin (e + f * x)) =
      a * c * I.cos (e + f * x) ^ 2 := by grind
  obtain ⟨u0, v0, w0, d1, d2, d3, d4, h4⟩ := L.conjugate_square (K := K) hj h1 h2
    (fun h => hn ▸ L.pow.int_defined _ _ h) (by grind) h3
  rw [mul_zpow] at h4
  have a1 := L.pow.pow_int a j
  have a2 := L.pow.pow_int c j
  have a3 := L.pow.int_defined a j (by grind)
  have a4 := L.pow.int_defined c j (by grind)
  rw [← hj] at a1 a2 a3 a4
  have a5 := L.alg.ne_zero _ _ d4
  have l := conjugate_slope (s' := I.cos (e + f * x) * f) (w' := -I.sin (e + f * x) * f)
    (b := b) (d := d) u0 v0 w0 h3 (by grind)
  refine ⟨by grind, by grind, by grind, by grind⟩

theorem rule90_v2fractional_real : CRule.HoldsFX rule90.heads rule90 .real :=
  ⟨by simp [Supported, rule90.heads], fun E _ => rule90_holdsF (Laws.realWith E)⟩

theorem rule90_v2fractional_complex : CRule.HoldsFX rule90.heads rule90 .complex :=
  ⟨by simp [Supported, rule90.heads], fun E _ => rule90_holdsF (Laws.complexWith E)⟩

theorem rule91_holdsF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule91.conditions rule91.body rule91.result rule91.integrals := by
  refine L.slope_rule _ (by rfl) (by decide) fun env hc x hN => ?_
  have hF := hN.self_of_nhds
  slope_values [rule91] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "g" =
      g, env "h" = h, env "m" = m, env "n" = n, env "p" = p at *
  generalize I.ext.fn "k" [m] = K at *
  have s := L.fn.sq (e + f * x)
  obtain ⟨q1, q2, _, ⟨n1, hn⟩, ⟨n2, hn2⟩, _, ⟨_, j, hj⟩, hc⟩ := hc
  obtain ⟨⟨hp, h1⟩, h2'⟩ := hF
  have h2 : P.powDefined (c + d * I.cos (e + f * x)) m := by
    have := L.pow.shift_defined _ _ (-n2) h2'
    rwa [show n + ((-n2 : ℤ) : 𝕜) = m by push_cast; grind] at this
  have v0' := L.pow.ne_zero _ _ h2
  have h5 := L.pow.pow_add_int (c + d * I.cos (e + f * x)) m n2 v0'
  rw [show m + (n2 : 𝕜) = n by grind] at h5
  have h6 := L.pow.pow_int (c + d * I.cos (e + f * x)) n2
  have h7 := L.pow.int_defined (c + d * I.cos (e + f * x)) n2 v0'
  rw [← hn2] at h6 h7
  have h3 : (a + b * I.cos (e + f * x)) * (c + d * I.cos (e + f * x)) =
      a * c * I.sin (e + f * x) ^ 2 := by grind
  obtain ⟨u0, v0, w0, d1, d2, d3, d4, h4⟩ := L.conjugate_square (K := K) hj h1 h2
    (fun h => hn ▸ L.pow.int_defined _ _ h) (by grind) h3
  rw [mul_zpow] at h4
  have a1 := L.pow.pow_int a j
  have a2 := L.pow.pow_int c j
  have a3 := L.pow.int_defined a j (by grind)
  have a4 := L.pow.int_defined c j (by grind)
  rw [← hj] at a1 a2 a3 a4
  have a5 := L.alg.ne_zero _ _ d4
  have l := conjugate_slope (s' := -I.sin (e + f * x) * f) (w' := I.cos (e + f * x) * f)
    (b := b) (d := d) u0 v0 w0 h3 (by grind)
  refine ⟨by grind, by grind, by grind, by grind⟩

theorem rule91_v2fractional_real : CRule.HoldsFX rule91.heads rule91 .real :=
  ⟨by simp [Supported, rule91.heads], fun E _ => rule91_holdsF (Laws.realWith E)⟩

theorem rule91_v2fractional_complex : CRule.HoldsFX rule91.heads rule91 .complex :=
  ⟨by simp [Supported, rule91.heads], fun E _ => rule91_holdsF (Laws.complexWith E)⟩

end OSR.Rubi.S4_7_9
