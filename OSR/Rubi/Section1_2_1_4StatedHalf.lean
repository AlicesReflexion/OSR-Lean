module

public import OSR.FractionalPower.Functions
public import OSR.Rubi.Stated.Section1_2_1_4List

@[expose] public section

/-! # RUBI 1.2.1.4: half-integer powers of a linear factor, mechanically stated rules

Proofs over `ℝ` under `fractional_powers/1` of rules stated in
`OSR/Rubi/Stated/Section1_2_1_4List.lean`: a half-integer power has a positive base, so a square
root can be split off. -/

namespace OSR.Rubi.Section1_2_1_4StatedHalf

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

private theorem pow4 (u : ℝ) : PowerExt.real.pow u 4 = u ^ 4 := by
  change u ^ (4 : ℝ) = u ^ 4
  exact_mod_cast Real.rpow_natCast u 4
private theorem def_r (u p : ℝ) :
    PowerExt.real.powDefined u p ↔ 0 < u ∨ u ≠ 0 ∧ ∃ k : ℤ, p = k := Iff.rfl
private theorem lt_r (u v : ℝ) : Interp.real.lt u v ↔ u < v := Iff.rfl
private theorem root_r (u : ℝ) : Interp.real.root u 2 = Real.sqrt u := rfl
private theorem rootDef_r (u : ℝ) : Interp.real.rootDefined u 2 ↔ 0 ≤ u := by
  simp [Interp.real, intValue?_eq]

/-- A nonzero base of the power `-1`. -/
private theorem ne_of {u : ℝ} {q : Prop} (hq : q → u ≠ 0)
    (h : q ∨ (0 < u ∨ u ≠ 0 ∧ ∃ k : ℤ, (-1 : ℝ) = k)) : u ≠ 0 :=
  h.elim hq fun h => h.elim (fun h => h.ne') fun h => h.1

/-- A power with a half-integer exponent has a positive base. -/
private theorem pos_of_half {u p : ℝ} (hp : ∃ k : ℤ, Interp.real.toInt? (p + 2⁻¹) = some k)
    (h : 0 < u ∨ u ≠ 0 ∧ ∃ k : ℤ, p = k) : 0 < u := by
  rcases h with h | ⟨-, k, hk⟩
  · exact h
  · obtain ⟨j, hj⟩ := hp
    have hj := (Interp.real.toInt?_eq _ _).1 hj
    rw [hk] at hj
    have h1 : 2 * k + 1 = 2 * j := by
      have h2 : (2 * k + 1 : ℝ) = 2 * j := by
        have hj' : (k : ℝ) + 2⁻¹ = j := hj
        linarith
      exact_mod_cast h2
    omega

private theorem half_up {u : ℝ} (p : ℝ) (h : 0 < u) :
    PowerExt.real.pow u (p + 2⁻¹) = PowerExt.real.pow u p * √u := by
  change u ^ (p + 2⁻¹) = u ^ p * √u
  rw [Real.rpow_add h, Real.sqrt_eq_rpow, one_div]

/-- 1.2.1.4 #102: splitting off a square root from a half-integer power. -/
theorem rubi1214r102_holdsF_real : Rubi.Section1_2_1_4List.rubi1214r102.HoldsF .real := by
  have K := PowerCalc.real
  change AntiderivRecHoldsF Interp.real PowerExt.real "x"
    Rubi.Section1_2_1_4List.rubi1214r102.conditions
    Rubi.Section1_2_1_4List.rubi1214r102.body Rubi.Section1_2_1_4List.rubi1214r102.result
      Rubi.Section1_2_1_4List.rubi1214r102.integrals
  intro env hcs t hF
  simp [Rubi.Section1_2_1_4List.rubi1214r102, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "g" = g, env "n" = n at *
  simp only [K.pow_neg_one, K.pow_two] at *
  simp only [def_r, root_r, rootDef_r] at *
  obtain ⟨h1, h2, h3⟩ := hF
  obtain ⟨-, -, -, hi⟩ := hcs
  have hu : ∀ᶠ x in 𝓝 t, 0 < f + g * x := h1.mono fun x h => pos_of_half hi h
  have hn := h3.mono fun x h => mul_ne_zero_iff.1 (ne_of (fun h => mul_ne_zero h.1 h.2) h)
  refine ⟨⟨⟨⟨hu.mono fun x h => h.le, h2⟩, ?_⟩, hu.mono fun x h => Or.inl h,
    hn.mono fun x h => Or.inl h.1⟩, fun Φ i => i.congr_deriv ?_⟩
  · filter_upwards [hu, hn] with x h h'
    exact Or.inl ⟨(Real.sqrt_pos.2 h).ne', h'.2⟩
  have u0 := hu.self_of_nhds
  have s0 := (Real.sqrt_pos.2 u0).ne'
  obtain ⟨n1, n2⟩ := hn.self_of_nhds
  rw [half_up n u0]
  field_simp

/-- 1.2.1.4 #103: splitting off a square root from a half-integer power. -/
theorem rubi1214r103_holdsF_real : Rubi.Section1_2_1_4List.rubi1214r103.HoldsF .real := by
  have K := PowerCalc.real
  change AntiderivRecHoldsF Interp.real PowerExt.real "x"
    Rubi.Section1_2_1_4List.rubi1214r103.conditions
    Rubi.Section1_2_1_4List.rubi1214r103.body Rubi.Section1_2_1_4List.rubi1214r103.result
      Rubi.Section1_2_1_4List.rubi1214r103.integrals
  intro env hcs t hF
  simp [Rubi.Section1_2_1_4List.rubi1214r103, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "g" = g, env
    "n" = n at *
  simp only [K.pow_neg_one, K.pow_two] at *
  simp only [def_r, root_r, rootDef_r] at *
  obtain ⟨h1, h2, h3⟩ := hF
  obtain ⟨-, -, hi⟩ := hcs
  have hu : ∀ᶠ x in 𝓝 t, 0 < f + g * x := h1.mono fun x h => pos_of_half hi h
  have hn := h3.mono fun x h => mul_ne_zero_iff.1 (ne_of (fun h => mul_ne_zero h.1 h.2) h)
  refine ⟨⟨⟨⟨hu.mono fun x h => h.le, h2⟩, ?_⟩, hu.mono fun x h => Or.inl h,
    hn.mono fun x h => Or.inl h.1⟩, fun Φ i => i.congr_deriv ?_⟩
  · filter_upwards [hu, hn] with x h h'
    exact Or.inl ⟨(Real.sqrt_pos.2 h).ne', h'.2⟩
  have u0 := hu.self_of_nhds
  have s0 := (Real.sqrt_pos.2 u0).ne'
  obtain ⟨n1, n2⟩ := hn.self_of_nhds
  rw [half_up n u0]
  field_simp

/-- 1.2.1.4 #61: splitting off a square root from a half-integer power. -/
theorem rubi1214r61_holdsF_real : Rubi.Section1_2_1_4List.rubi1214r61.HoldsF .real := by
  have K := PowerCalc.real
  change AntiderivRecHoldsF Interp.real PowerExt.real "x"
    Rubi.Section1_2_1_4List.rubi1214r61.conditions
    Rubi.Section1_2_1_4List.rubi1214r61.body Rubi.Section1_2_1_4List.rubi1214r61.result
      Rubi.Section1_2_1_4List.rubi1214r61.integrals
  intro env hcs t hF
  simp [Rubi.Section1_2_1_4List.rubi1214r61, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "g" = g, env "m" = m at *
  simp only [K.pow_neg_one, K.pow_two] at *
  simp only [def_r, lt_r, root_r, rootDef_r] at *
  obtain ⟨h1, h2, h3⟩ := hF
  obtain ⟨-, -, hi, -⟩ := hcs
  have hu : ∀ᶠ x in 𝓝 t, 0 < d + e * x := h1.mono fun x h => pos_of_half hi h
  have hn := h3.mono fun x h => mul_ne_zero_iff.1 (ne_of (fun h => mul_ne_zero h.1 h.2) h)
  refine ⟨⟨⟨⟨hu.mono fun x h => h.le, h2⟩, ?_⟩, hu.mono fun x h => Or.inl h,
    hn.mono fun x h => Or.inl h.2⟩, fun Φ i => i.congr_deriv ?_⟩
  · filter_upwards [hu, hn] with x h h'
    exact Or.inl ⟨(Real.sqrt_pos.2 h).ne', h'.1⟩
  have u0 := hu.self_of_nhds
  have s0 := (Real.sqrt_pos.2 u0).ne'
  obtain ⟨n1, n2⟩ := hn.self_of_nhds
  rw [half_up m u0]
  field_simp

/-- 1.2.1.4 #62: splitting off a square root from a half-integer power. -/
theorem rubi1214r62_holdsF_real : Rubi.Section1_2_1_4List.rubi1214r62.HoldsF .real := by
  have K := PowerCalc.real
  change AntiderivRecHoldsF Interp.real PowerExt.real "x"
    Rubi.Section1_2_1_4List.rubi1214r62.conditions
    Rubi.Section1_2_1_4List.rubi1214r62.body Rubi.Section1_2_1_4List.rubi1214r62.result
      Rubi.Section1_2_1_4List.rubi1214r62.integrals
  intro env hcs t hF
  simp [Rubi.Section1_2_1_4List.rubi1214r62, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "g" = g, env
    "m" = m at *
  simp only [K.pow_neg_one, K.pow_two] at *
  simp only [def_r, lt_r, root_r, rootDef_r] at *
  obtain ⟨h1, h2, h3⟩ := hF
  obtain ⟨-, hi, -⟩ := hcs
  have hu : ∀ᶠ x in 𝓝 t, 0 < d + e * x := h1.mono fun x h => pos_of_half hi h
  have hn := h3.mono fun x h => mul_ne_zero_iff.1 (ne_of (fun h => mul_ne_zero h.1 h.2) h)
  refine ⟨⟨⟨⟨hu.mono fun x h => h.le, h2⟩, ?_⟩, hu.mono fun x h => Or.inl h,
    hn.mono fun x h => Or.inl h.2⟩, fun Φ i => i.congr_deriv ?_⟩
  · filter_upwards [hu, hn] with x h h'
    exact Or.inl ⟨(Real.sqrt_pos.2 h).ne', h'.1⟩
  have u0 := hu.self_of_nhds
  have s0 := (Real.sqrt_pos.2 u0).ne'
  obtain ⟨n1, n2⟩ := hn.self_of_nhds
  rw [half_up m u0]
  field_simp

end OSR.Rubi.Section1_2_1_4StatedHalf
