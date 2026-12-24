module

public import OSR.Rubi.C4.S4_5_2_2.Stated
public import OSR.Toolkit.LocallyConstantSquares

@[expose] public section

/-!
# Rubi section 4.5.2.2: a locally constant factor taken out of the integral

The factor has the logarithmic derivative 0 (`Laws.slope_rule`).
-/

namespace OSR.Rubi.S4_5_2_2

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

theorem rule10_holdsF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule10.conditions rule10.body rule10.result rule10.integrals := by
  refine L.slope_rule _ (by rfl) (by decide) fun env hc x hN => ?_
  have hF := hN.self_of_nhds
  slope_values [rule10] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "m" =
      m at *
  obtain ⟨q1, q2, ⟨j, hj⟩, hc⟩ := hc
  obtain ⟨⟨d0, d1, h1⟩, d2, h2⟩ := hF
  have s := L.fn.sq (e + f * x)
  have n0 := L.fn.csc_ne _ d1
  have e1 := L.fn.csc_eq (e + f * x)
  have e2 := L.fn.cot_eq (e + f * x)
  have h3 : (a + b * I.fn .csc (e + f * x)) * (c + d * I.fn .csc (e + f * x)) =
      -1 * a * c * I.fn .cot (e + f * x) ^ 2 := by grind
  obtain ⟨u0, v0, w0, r1, r2, h4, h5, h6⟩ := L.conjugate_half hj h1 h2 (by grind) h3
  have d3 := L.fn.cot_of _ n0
  have d4 := FnDeriv.csc L.fn d1 rfl
  have d5 := FnDeriv.cot L.fn d3 rfl
  have l := conjugate_slope (s' := -(I.fn .csc (e + f * x) * I.fn .cot (e + f * x)) * f)
    (w' := -(1 + I.fn .cot (e + f * x) ^ 2) * f) (b := b) (d := d) u0 v0 w0 h3 (by
      have q3 : b * d = -1 * a * c :=
        mul_left_cancel₀ (show a ≠ 0 by grind) (by linear_combination b * q1 + c * q2)
      have q4 : I.fn .cot (e + f * x) ^ 2 = I.fn .csc (e + f * x) ^ 2 - 1 := by
        rw [e1, e2]; field_simp; linear_combination s
      linear_combination (-(I.fn .csc (e + f * x) * I.fn .cot (e + f * x)) * f) * q1 -
        2 * I.fn .csc (e + f * x) ^ 2 * I.fn .cot (e + f * x) * f * q3 -
        2 * a * c * I.fn .cot (e + f * x) * f * q4)
  clear s n0 e1 e2 h3 q1 q2
  refine ⟨by grind, by grind, by grind, by grind⟩

theorem rule10_fractional_real : rule10.HoldsF .real :=
  rule10_holdsF (Laws.real)

theorem rule10_fractional_complex : rule10.HoldsF .complex :=
  rule10_holdsF (Laws.complex)

theorem rule14_holdsF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule14.conditions rule14.body rule14.result rule14.integrals := by
  refine L.slope_rule _ (by rfl) (by decide) fun env hc x hN => ?_
  have hF := hN.self_of_nhds
  slope_values [rule14] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "g" =
      g, env "m" = m, env "p" = p at *
  obtain ⟨q1, q2, ⟨j, hj⟩, hc⟩ := hc
  obtain ⟨⟨d0, d1, h1⟩, d2, h2⟩ := hF
  have s := L.fn.sq (e + f * x)
  have n0 := L.fn.csc_ne _ d1
  have e1 := L.fn.csc_eq (e + f * x)
  have e2 := L.fn.cot_eq (e + f * x)
  have h3 : (a + b * I.fn .csc (e + f * x)) * (c + d * I.fn .csc (e + f * x)) =
      -1 * a * c * I.fn .cot (e + f * x) ^ 2 := by grind
  obtain ⟨u0, v0, w0, r1, r2, h4, h5, h6⟩ := L.conjugate_half hj h1 h2 (by grind) h3
  have d3 := L.fn.cot_of _ n0
  have d4 := FnDeriv.csc L.fn d1 rfl
  have d5 := FnDeriv.cot L.fn d3 rfl
  have l := conjugate_slope (s' := -(I.fn .csc (e + f * x) * I.fn .cot (e + f * x)) * f)
    (w' := -(1 + I.fn .cot (e + f * x) ^ 2) * f) (b := b) (d := d) u0 v0 w0 h3 (by
      have q3 : b * d = -1 * a * c :=
        mul_left_cancel₀ (show a ≠ 0 by grind) (by linear_combination b * q1 + c * q2)
      have q4 : I.fn .cot (e + f * x) ^ 2 = I.fn .csc (e + f * x) ^ 2 - 1 := by
        rw [e1, e2]; field_simp; linear_combination s
      linear_combination (-(I.fn .csc (e + f * x) * I.fn .cot (e + f * x)) * f) * q1 -
        2 * I.fn .csc (e + f * x) ^ 2 * I.fn .cot (e + f * x) * f * q3 -
        2 * a * c * I.fn .cot (e + f * x) * f * q4)
  clear s n0 e1 e2 h3 q1 q2
  refine ⟨by grind, by grind, by grind, by grind⟩

theorem rule14_fractional_real : rule14.HoldsF .real :=
  rule14_holdsF (Laws.real)

theorem rule14_fractional_complex : rule14.HoldsF .complex :=
  rule14_holdsF (Laws.complex)

end OSR.Rubi.S4_5_2_2
