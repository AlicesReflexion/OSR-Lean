module

public import OSR.FractionalPower.Functions
public import OSR.Rubi.Stated.Section5_1_4
public import OSR.Rubi.Stated.Section5_1_5
public import OSR.Rubi.Stated.Section7_1_4
public import OSR.Rubi.Stated.Section7_1_5
public import OSR.Rubi.Stated.Section7_2_5

@[expose] public section

/-! # RUBI 5.1, 7.1 and 7.2: half-integer powers next to an inverse function, mechanically stated
  rules

Proofs over `ℝ` under `fractional_powers/1` of rules stated in `OSR/Rubi/Stated/`: a
half-integer power has a positive base, so a square root can be split off or absorbed. -/

namespace OSR.Rubi.Section5_7StatedHalf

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

private theorem half_down {u : ℝ} (p : ℝ) (h : 0 < u) :
    PowerExt.real.pow u p = √u * PowerExt.real.pow u (p + -2⁻¹) := by
  have e := half_up (p + -2⁻¹) h
  rw [neg_add_cancel_right] at e
  rw [e, mul_comm]

/-- 5.1.4 #43: moving a square root out of a half-integer power. -/
theorem rubi514r43_holdsF_real : Rubi.Section5_1_4.rubi514r43.HoldsF .real := by
  have K := PowerCalc.real
  change AntiderivRecHoldsF Interp.real PowerExt.real "x" Rubi.Section5_1_4.rubi514r43.conditions
    Rubi.Section5_1_4.rubi514r43.body Rubi.Section5_1_4.rubi514r43.result
      Rubi.Section5_1_4.rubi514r43.integrals
  intro env hcs t hF
  simp [Rubi.Section5_1_4.rubi514r43, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "n" = n, env "p" = p at *
  simp only [K.pow_neg_one, K.pow_two] at *
  simp only [def_r, lt_r, root_r, rootDef_r] at *
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hF
  obtain ⟨-, hi, -⟩ := hcs
  have hu : ∀ᶠ x in 𝓝 t, 0 < d + e * x ^ 2 := h2.mono fun x h => pos_of_half hi h
  refine ⟨⟨⟨⟨h3, h4⟩, hu.mono fun x h => h.le, hu.mono fun x h => Or.inl (Real.sqrt_pos.2 h).ne'⟩,
    h1, hu.mono fun x h => Or.inl h⟩,
    fun Φ i => i.congr_deriv ?_⟩
  have s0 := (Real.sqrt_pos.2 hu.self_of_nhds).ne'
  rw [half_up p hu.self_of_nhds]
  generalize √(d + e * t ^ 2) = S at *
  field_simp

/-- 5.1.4 #44: moving a square root out of a half-integer power. -/
theorem rubi514r44_holdsF_real : Rubi.Section5_1_4.rubi514r44.HoldsF .real := by
  have K := PowerCalc.real
  change AntiderivRecHoldsF Interp.real PowerExt.real "x" Rubi.Section5_1_4.rubi514r44.conditions
    Rubi.Section5_1_4.rubi514r44.body Rubi.Section5_1_4.rubi514r44.result
      Rubi.Section5_1_4.rubi514r44.integrals
  intro env hcs t hF
  simp [Rubi.Section5_1_4.rubi514r44, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "n" = n, env "p" = p at *
  simp only [K.pow_neg_one, K.pow_two] at *
  simp only [def_r, lt_r, root_r, rootDef_r] at *
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hF
  obtain ⟨-, hi, -⟩ := hcs
  have hu : ∀ᶠ x in 𝓝 t, 0 < d + e * x ^ 2 := h2.mono fun x h => pos_of_half hi h
  refine ⟨⟨⟨⟨h3, h4⟩, hu.mono fun x h => h.le, hu.mono fun x h => Or.inl (Real.sqrt_pos.2 h).ne'⟩,
    h1, hu.mono fun x h => Or.inl h⟩,
    fun Φ i => i.congr_deriv ?_⟩
  have s0 := (Real.sqrt_pos.2 hu.self_of_nhds).ne'
  rw [half_up p hu.self_of_nhds]
  generalize √(d + e * t ^ 2) = S at *
  field_simp

/-- 5.1.5 #25: moving a square root out of a half-integer power. -/
theorem rubi515r25_holdsF_real : Rubi.Section5_1_5.rubi515r25.HoldsF .real := by
  have K := PowerCalc.real
  change AntiderivRecHoldsF Interp.real PowerExt.real "x" Rubi.Section5_1_5.rubi515r25.conditions
    Rubi.Section5_1_5.rubi515r25.body Rubi.Section5_1_5.rubi515r25.result
      Rubi.Section5_1_5.rubi515r25.integrals
  intro env hcs t hF
  simp [Rubi.Section5_1_5.rubi515r25, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "g" = g, env "m" = m, env "n" = n, env "p" = p at *
  simp only [K.pow_neg_one, K.pow_two] at *
  simp only [def_r, lt_r, root_r, rootDef_r] at *
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hF
  obtain ⟨-, -, hi, -⟩ := hcs
  have hu : ∀ᶠ x in 𝓝 t, 0 < d + e * x ^ 2 := h2.mono fun x h => pos_of_half hi h
  refine ⟨⟨⟨⟨h3, h4⟩, hu.mono fun x h => h.le, hu.mono fun x h => Or.inl (Real.sqrt_pos.2 h).ne'⟩,
    h1, hu.mono fun x h => Or.inl h⟩,
    fun Φ i => i.congr_deriv ?_⟩
  have s0 := (Real.sqrt_pos.2 hu.self_of_nhds).ne'
  rw [half_up p hu.self_of_nhds]
  generalize √(d + e * t ^ 2) = S at *
  field_simp

/-- 5.1.5 #26: moving a square root out of a half-integer power. -/
theorem rubi515r26_holdsF_real : Rubi.Section5_1_5.rubi515r26.HoldsF .real := by
  have K := PowerCalc.real
  change AntiderivRecHoldsF Interp.real PowerExt.real "x" Rubi.Section5_1_5.rubi515r26.conditions
    Rubi.Section5_1_5.rubi515r26.body Rubi.Section5_1_5.rubi515r26.result
      Rubi.Section5_1_5.rubi515r26.integrals
  intro env hcs t hF
  simp [Rubi.Section5_1_5.rubi515r26, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "g" = g, env "m" = m, env "n" = n, env "p" = p at *
  simp only [K.pow_neg_one, K.pow_two] at *
  simp only [def_r, lt_r, root_r, rootDef_r] at *
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hF
  obtain ⟨-, -, hi, -⟩ := hcs
  have hu : ∀ᶠ x in 𝓝 t, 0 < d + e * x ^ 2 := h2.mono fun x h => pos_of_half hi h
  refine ⟨⟨⟨⟨h3, h4⟩, hu.mono fun x h => h.le, hu.mono fun x h => Or.inl (Real.sqrt_pos.2 h).ne'⟩,
    h1, hu.mono fun x h => Or.inl h⟩,
    fun Φ i => i.congr_deriv ?_⟩
  have s0 := (Real.sqrt_pos.2 hu.self_of_nhds).ne'
  rw [half_up p hu.self_of_nhds]
  generalize √(d + e * t ^ 2) = S at *
  field_simp

/-- 5.1.5 #17: moving a square root out of a half-integer power. -/
theorem rubi515r17_holdsF_real : Rubi.Section5_1_5.rubi515r17.HoldsF .real := by
  have K := PowerCalc.real
  change AntiderivRecHoldsF Interp.real PowerExt.real "x" Rubi.Section5_1_5.rubi515r17.conditions
    Rubi.Section5_1_5.rubi515r17.body Rubi.Section5_1_5.rubi515r17.result
      Rubi.Section5_1_5.rubi515r17.integrals
  intro env hcs t hF
  simp [Rubi.Section5_1_5.rubi515r17, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "g" = g, env "m" = m, env "n" = n, env "p" = p at *
  simp only [K.pow_neg_one, K.pow_two] at *
  simp only [def_r, lt_r, root_r, rootDef_r] at *
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hF
  obtain ⟨-, -, hi, -⟩ := hcs
  have hu : ∀ᶠ x in 𝓝 t, 0 < d + e * x ^ 2 := h2.mono fun x h => pos_of_half hi h
  refine ⟨⟨⟨hu.mono fun x h => h.le, h3, h4⟩, h1, hu.mono fun x h => Or.inl h⟩,
    fun Φ i => i.congr_deriv ?_⟩
  rw [half_down p hu.self_of_nhds]
  ring

/-- 5.1.5 #18: moving a square root out of a half-integer power. -/
theorem rubi515r18_holdsF_real : Rubi.Section5_1_5.rubi515r18.HoldsF .real := by
  have K := PowerCalc.real
  change AntiderivRecHoldsF Interp.real PowerExt.real "x" Rubi.Section5_1_5.rubi515r18.conditions
    Rubi.Section5_1_5.rubi515r18.body Rubi.Section5_1_5.rubi515r18.result
      Rubi.Section5_1_5.rubi515r18.integrals
  intro env hcs t hF
  simp [Rubi.Section5_1_5.rubi515r18, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "g" = g, env "m" = m, env "n" = n, env "p" = p at *
  simp only [K.pow_neg_one, K.pow_two] at *
  simp only [def_r, lt_r, root_r, rootDef_r] at *
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hF
  obtain ⟨-, -, hi, -⟩ := hcs
  have hu : ∀ᶠ x in 𝓝 t, 0 < d + e * x ^ 2 := h2.mono fun x h => pos_of_half hi h
  refine ⟨⟨⟨hu.mono fun x h => h.le, h3, h4⟩, h1, hu.mono fun x h => Or.inl h⟩,
    fun Φ i => i.congr_deriv ?_⟩
  rw [half_down p hu.self_of_nhds]
  ring

/-- 7.1.4 #22: moving a square root out of a half-integer power. -/
theorem rubi714r22_holdsF_real : Rubi.Section7_1_4.rubi714r22.HoldsF .real := by
  have K := PowerCalc.real
  change AntiderivRecHoldsF Interp.real PowerExt.real "x" Rubi.Section7_1_4.rubi714r22.conditions
    Rubi.Section7_1_4.rubi714r22.body Rubi.Section7_1_4.rubi714r22.result
      Rubi.Section7_1_4.rubi714r22.integrals
  intro env hcs t hF
  simp [Rubi.Section7_1_4.rubi714r22, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "n" = n, env "p" = p at *
  simp only [K.pow_neg_one, K.pow_two] at *
  simp only [def_r, lt_r, root_r, rootDef_r] at *
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hF
  obtain ⟨-, hi, -⟩ := hcs
  have hu : ∀ᶠ x in 𝓝 t, 0 < d + e * x ^ 2 := h2.mono fun x h => pos_of_half hi h
  refine ⟨⟨⟨⟨h3, h4⟩, hu.mono fun x h => h.le, hu.mono fun x h => Or.inl (Real.sqrt_pos.2 h).ne'⟩,
    h1, hu.mono fun x h => Or.inl h⟩,
    fun Φ i => i.congr_deriv ?_⟩
  have s0 := (Real.sqrt_pos.2 hu.self_of_nhds).ne'
  rw [half_up p hu.self_of_nhds]
  generalize √(d + e * t ^ 2) = S at *
  field_simp

/-- 7.1.5 #13: moving a square root out of a half-integer power. -/
theorem rubi715r13_holdsF_real : Rubi.Section7_1_5.rubi715r13.HoldsF .real := by
  have K := PowerCalc.real
  change AntiderivRecHoldsF Interp.real PowerExt.real "x" Rubi.Section7_1_5.rubi715r13.conditions
    Rubi.Section7_1_5.rubi715r13.body Rubi.Section7_1_5.rubi715r13.result
      Rubi.Section7_1_5.rubi715r13.integrals
  intro env hcs t hF
  simp [Rubi.Section7_1_5.rubi715r13, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "g" = g, env "m" = m, env "n" = n, env "p" = p at *
  simp only [K.pow_neg_one, K.pow_two] at *
  simp only [def_r, lt_r, root_r, rootDef_r] at *
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hF
  obtain ⟨-, -, hi, -⟩ := hcs
  have hu : ∀ᶠ x in 𝓝 t, 0 < d + e * x ^ 2 := h2.mono fun x h => pos_of_half hi h
  refine ⟨⟨⟨⟨h3, h4⟩, hu.mono fun x h => h.le, hu.mono fun x h => Or.inl (Real.sqrt_pos.2 h).ne'⟩,
    h1, hu.mono fun x h => Or.inl h⟩,
    fun Φ i => i.congr_deriv ?_⟩
  have s0 := (Real.sqrt_pos.2 hu.self_of_nhds).ne'
  rw [half_up p hu.self_of_nhds]
  generalize √(d + e * t ^ 2) = S at *
  field_simp

/-- 7.1.5 #9: moving a square root out of a half-integer power. -/
theorem rubi715r9_holdsF_real : Rubi.Section7_1_5.rubi715r9.HoldsF .real := by
  have K := PowerCalc.real
  change AntiderivRecHoldsF Interp.real PowerExt.real "x" Rubi.Section7_1_5.rubi715r9.conditions
    Rubi.Section7_1_5.rubi715r9.body Rubi.Section7_1_5.rubi715r9.result
      Rubi.Section7_1_5.rubi715r9.integrals
  intro env hcs t hF
  simp [Rubi.Section7_1_5.rubi715r9, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "g" = g, env "m" = m, env "n" = n, env "p" = p at *
  simp only [K.pow_neg_one, K.pow_two] at *
  simp only [def_r, lt_r, root_r, rootDef_r] at *
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hF
  obtain ⟨-, -, hi, -⟩ := hcs
  have hu : ∀ᶠ x in 𝓝 t, 0 < d + e * x ^ 2 := h2.mono fun x h => pos_of_half hi h
  refine ⟨⟨⟨hu.mono fun x h => h.le, h3, h4⟩, h1, hu.mono fun x h => Or.inl h⟩,
    fun Φ i => i.congr_deriv ?_⟩
  rw [half_down p hu.self_of_nhds]
  ring

/-- 7.2.5 #11: moving a square root out of a half-integer power. -/
theorem rubi725r11_holdsF_real : Rubi.Section7_2_5.rubi725r11.HoldsF .real := by
  have K := PowerCalc.real
  change AntiderivRecHoldsF Interp.real PowerExt.real "x" Rubi.Section7_2_5.rubi725r11.conditions
    Rubi.Section7_2_5.rubi725r11.body Rubi.Section7_2_5.rubi725r11.result
      Rubi.Section7_2_5.rubi725r11.integrals
  intro env hcs t hF
  simp [Rubi.Section7_2_5.rubi725r11, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d1" = d1, env "d2" = d2, env "e1" = e1,
    env "e2" = e2, env "f" = f, env "g" = g, env "m" = m, env "n" = n, env "p" = p at *
  simp only [K.pow_neg_one] at *
  simp only [def_r, lt_r, root_r, rootDef_r] at *
  obtain ⟨⟨⟨h1, h2⟩, h5⟩, h3, h4⟩ := hF
  obtain ⟨-, -, -, hi, -⟩ := hcs
  have hu : ∀ᶠ x in 𝓝 t, 0 < d1 + e1 * x := h2.mono fun x h => pos_of_half hi h
  have hv : ∀ᶠ x in 𝓝 t, 0 < d2 + e2 * x := h5.mono fun x h => pos_of_half hi h
  refine ⟨⟨⟨⟨hu.mono fun x h => h.le, hv.mono fun x h => h.le⟩, h3, h4⟩,
    ⟨h1, hu.mono fun x h => Or.inl h⟩, hv.mono fun x h => Or.inl h⟩,
    fun Φ i => i.congr_deriv ?_⟩
  rw [half_down p hu.self_of_nhds]
  rw [half_down p hv.self_of_nhds]
  ring

end OSR.Rubi.Section5_7StatedHalf
