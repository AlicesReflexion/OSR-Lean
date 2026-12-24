module

public import OSR.Rubi.C1.S1_1_2_1.Stated
public import OSR.Toolkit.LocallyConstantSquares
public import OSR.Toolkit.PositiveFactor

@[expose] public section

/-!
# Rubi section 1.1.2.1: a locally constant factor taken out of the integral

The factor has the logarithmic derivative 0 (`Laws.slope_rule`).
-/

namespace OSR.Rubi.S1_1_2_1

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

theorem rule7_holdsF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P)
    (Z : PositiveFactor I P) :
    AntiderivRecHoldsF I P "x" rule7.conditions rule7.body rule7.result rule7.integrals := by
  refine L.slope_rule _ (by rfl) (by decide) fun env hc x hN => ?_
  have hF := hN.self_of_nhds
  slope_values [rule7] at hc hF ⊢
  generalize env "a" = a, env "b" = b at *
  obtain ⟨ha, hb⟩ := hc
  obtain ⟨h1, h2⟩ := hF
  have a0 : a ≠ 0 := L.pow.ne_zero _ _ (Z.defined a 0 ha)
  have e : a + b * x ^ 2 = a * (1 + b * x ^ 2 * a⁻¹) := by field_simp
  have d1 : P.powDefined (a + b * x ^ 2) (5 * 4⁻¹) :=
    h1.resolve_left fun ⟨k, hk, _⟩ => not_quarter 5 (by decide) ⟨k, by exact_mod_cast hk⟩
  have d2 : P.powDefined (1 + b * x ^ 2 * a⁻¹) (5 * 4⁻¹) := Z.cancel a _ _ ha (e ▸ d1)
  have u0 := L.pow.ne_zero _ _ d1
  have v0 := L.pow.ne_zero _ _ d2
  have h3 := L.alg.ne_zero _ _ d2
  have s : ∀ {u : 𝕜}, P.powDefined u (5 * 4⁻¹) → P.powDefined u (1 * 4⁻¹) ∧
      P.pow u (5 * 4⁻¹) = P.pow u (1 * 4⁻¹) * u := fun {u} h => by
    have e2 : (5 : 𝕜) * 4⁻¹ = 1 * 4⁻¹ + 1 := by norm_num
    rw [e2] at h ⊢
    exact ⟨L.dom_add_one.1 h, L.pow_add_one (L.pow.ne_zero _ _ h)⟩
  obtain ⟨d3, e3⟩ := s d1
  obtain ⟨d4, e4⟩ := s d2
  have h4 := L.alg.ne_zero _ _ d3
  have h5 := L.alg.ne_zero _ _ d4
  refine ⟨by grind, by grind, by grind, ?_⟩
  rw [e3, e4]
  generalize P.pow (1 + b * x ^ 2 * a⁻¹) (1 * 4⁻¹) = X1 at *
  generalize P.pow (a + b * x ^ 2) (1 * 4⁻¹) = X2 at *
  generalize 1 + b * x ^ 2 * a⁻¹ = X3 at *
  rw [e]
  field_simp

theorem rule7_fractional_real : rule7.HoldsF .real :=
  rule7_holdsF (Laws.real) (PositiveFactor.realWith .none)

theorem rule7_fractional_complex : rule7.HoldsF .complex :=
  rule7_holdsF (Laws.complex) (PositiveFactor.complexWith .none)

theorem rule21_holdsF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P)
    (Z : PositiveFactor I P) :
    AntiderivRecHoldsF I P "x" rule21.conditions rule21.body rule21.result rule21.integrals := by
  refine L.slope_rule _ (by rfl) (by decide) fun env hc x hN => ?_
  have hF := hN.self_of_nhds
  slope_values [rule21] at hc hF ⊢
  generalize env "a" = a, env "b" = b at *
  obtain ⟨ha, hb⟩ := hc
  obtain ⟨h1, h2⟩ := hF
  have a0 : a ≠ 0 := L.pow.ne_zero _ _ (Z.defined a 0 ha)
  have e : a + b * x ^ 2 = a * (1 + b * x ^ 2 * a⁻¹) := by field_simp
  have d1 : P.powDefined (a + b * x ^ 2) (1 * 4⁻¹) :=
    h1.resolve_left fun ⟨k, hk, _⟩ => not_quarter 1 (by decide) ⟨k, by exact_mod_cast hk⟩
  have d2 : P.powDefined (1 + b * x ^ 2 * a⁻¹) (1 * 4⁻¹) := Z.cancel a _ _ ha (e ▸ d1)
  have u0 := L.pow.ne_zero _ _ d1
  have v0 := L.pow.ne_zero _ _ d2
  have h3 := L.alg.ne_zero _ _ d2
  refine ⟨by grind, by grind, by grind, by grind⟩

theorem rule21_fractional_real : rule21.HoldsF .real :=
  rule21_holdsF (Laws.real) (PositiveFactor.realWith .none)

theorem rule21_fractional_complex : rule21.HoldsF .complex :=
  rule21_holdsF (Laws.complex) (PositiveFactor.complexWith .none)

theorem rule25_holdsF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P)
    (Z : PositiveFactor I P) :
    AntiderivRecHoldsF I P "x" rule25.conditions rule25.body rule25.result rule25.integrals := by
  refine L.slope_rule _ (by rfl) (by decide) fun env hc x hN => ?_
  have hF := hN.self_of_nhds
  slope_values [rule25] at hc hF ⊢
  generalize env "a" = a, env "b" = b at *
  obtain ⟨ha, hb⟩ := hc
  obtain ⟨h1, h2⟩ := hF
  have a0 : a ≠ 0 := L.pow.ne_zero _ _ (Z.defined a 0 ha)
  have e : a + b * x ^ 2 = a * (1 + b * x ^ 2 * a⁻¹) := by field_simp
  have d1 : P.powDefined (a + b * x ^ 2) (3 * 4⁻¹) :=
    h1.resolve_left fun ⟨k, hk, _⟩ => not_quarter 3 (by decide) ⟨k, by exact_mod_cast hk⟩
  have d2 : P.powDefined (1 + b * x ^ 2 * a⁻¹) (3 * 4⁻¹) := Z.cancel a _ _ ha (e ▸ d1)
  have u0 := L.pow.ne_zero _ _ d1
  have v0 := L.pow.ne_zero _ _ d2
  have h3 := L.alg.ne_zero _ _ d2
  refine ⟨by grind, by grind, by grind, by grind⟩

theorem rule25_fractional_real : rule25.HoldsF .real :=
  rule25_holdsF (Laws.real) (PositiveFactor.realWith .none)

theorem rule25_fractional_complex : rule25.HoldsF .complex :=
  rule25_holdsF (Laws.complex) (PositiveFactor.complexWith .none)

end OSR.Rubi.S1_1_2_1
