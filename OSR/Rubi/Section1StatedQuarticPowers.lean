module

public import OSR.FractionalPower.Functions
public import OSR.Rubi.Stated.Section1_1_3_2
public import OSR.Rubi.Stated.Section1_2_2_3

@[expose] public section

/-! # RUBI 1.1.3.2 and 1.2.2.3: powers of `a + b x⁴`, mechanically stated rules

Proofs over `ℝ` under `fractional_powers/1` of rules stated in `OSR/Rubi/Stated/`. In both rules the
exponent of `a + b x⁴` is not an integer, so a defined integrand has `a + b x⁴ > 0` near `x`. -/

namespace OSR.Rubi.Section1StatedQuarticPowers

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

private theorem pow_r (u p : ℝ) : PowerExt.real.pow u p = u ^ p := rfl
private theorem def_r (u p : ℝ) :
    PowerExt.real.powDefined u p ↔ 0 < u ∨ u ≠ 0 ∧ ∃ k : ℤ, p = k := Iff.rfl
private theorem four (x : ℝ) : x ^ (4 : ℝ) = x ^ 4 := by
  rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]

/-- `5 / 4` is not an integer. -/
private theorem not_int_five_fourths : ¬∃ k : ℤ, (5 : ℝ) * 4⁻¹ = k := by
  rintro ⟨k, hk⟩
  have h1 : (1 : ℤ) < k := by exact_mod_cast (show (1 : ℝ) < k by rw [← hk]; norm_num)
  have h2 : k < 2 := by exact_mod_cast (show (k : ℝ) < 2 by rw [← hk]; norm_num)
  omega

/-- 1.1.3.2 #23, recurrence for `x^m / (a + b x⁴)^(5/4)` with `b / a > 0` and `m = 4 k + 2`,
`k < 0`. -/
theorem rubi1132r23_holdsF_real : Rubi.Section1_1_3_2.rubi1132r23.HoldsF .real := by
  have K := PowerCalc.real
  change AntiderivRecHoldsF Interp.real PowerExt.real "x" Rubi.Section1_1_3_2.rubi1132r23.conditions
    Rubi.Section1_1_3_2.rubi1132r23.body Rubi.Section1_1_3_2.rubi1132r23.result
      Rubi.Section1_1_3_2.rubi1132r23.integrals
  intro env hcs t hF
  simp [Rubi.Section1_1_3_2.rubi1132r23, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "m" = m at *
  simp only [K.pow_neg_one, pow_r, def_r, four] at *
  obtain ⟨⟨ha, -⟩, ⟨n, hn⟩, hneg⟩ := hcs
  have ha : a ≠ 0 := by rcases ha with h | h | h; exacts [h, h.ne', h.1]
  rw [Interp.real.toInt?_eq] at hn
  have hm : m = 4 * n + 2 := by linarith
  have hm1 : m + 1 ≠ 0 := by
    have h0 : (n : ℝ) < 0 := by rw [← hn]; exact hneg
    have h1 : n < 0 := by exact_mod_cast h0
    have : (n : ℝ) ≤ -1 := by exact_mod_cast (show n ≤ -1 by omega)
    rw [hm]
    exact ne_of_lt (by linarith)
  obtain ⟨hX, hQ5, -⟩ := hF
  have hX : ∀ᶠ x in 𝓝 t, x ≠ 0 := hX.mono fun x h => by rcases h with h | h; exacts [h.ne', h.1]
  have hQ : ∀ᶠ x in 𝓝 t, 0 < a + b * x ^ 4 := hQ5.mono fun x h => by
    rcases h with ⟨k, hk, -⟩ | h | ⟨-, h⟩
    · exact absurd ⟨k, (Interp.real.toInt?_eq _ _).1 hk⟩ not_int_five_fourths
    · exact h
    · exact absurd h not_int_five_fourths
  have ht0 := hX.self_of_nhds
  have hQ0 := hQ.self_of_nhds
  refine ⟨⟨hX.mono fun x h => Or.inr ⟨h, 4 * n + 6, by push_cast; linarith⟩,
    hQ.mono fun x h => Or.inr (Or.inl h),
    hQ.mono fun x h => Or.inl (Real.rpow_pos_of_pos h _).ne'⟩, fun Φ i1 => ⟨⟨⟨hX.mono fun x h =>
      Or.inr ⟨h, 4 * n + 3, by push_cast; linarith⟩, hQ.mono fun x h => Or.inr (Or.inl h),
    hQ.mono fun x h => Or.inl ⟨⟨ha, hm1⟩, (Real.rpow_pos_of_pos h _).ne'⟩⟩, Or.inl ⟨ha, hm1⟩⟩, ?_⟩⟩
  have dX := Real.hasDerivAt_rpow_const (p := m + 1) (Or.inl ht0)
  have dQq := (((hasDerivAt_pow 4 t).const_mul b).const_add a).rpow_const (p := 4⁻¹)
    (Or.inl hQ0.ne')
  have hR : (a + b * t ^ 4) ^ (4⁻¹ : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hQ0 _).ne'
  have hD : a * (m + 1) * (a + b * t ^ 4) ^ (4⁻¹ : ℝ) ≠ 0 := mul_ne_zero (mul_ne_zero ha hm1) hR
  have main := (dX.mul ((dQq.const_mul (a * (m + 1))).inv hD)).add
    (i1.const_mul (b * m * (a * (m + 1))⁻¹)).neg
  refine main.congr_deriv ?_
  simp only [Pi.inv_apply]
  rw [show m + 1 - 1 = m by ring, show m + 4 = m + ((4 : ℕ) : ℝ) by norm_num,
    Real.rpow_add_natCast ht0, Real.rpow_add_one ht0, show (5 : ℝ) * 4⁻¹ = 4⁻¹ + 1 by norm_num,
    Real.rpow_add hQ0, Real.rpow_one, Real.rpow_sub_one hQ0.ne']
  have hT : t ^ m ≠ 0 := by
    rw [hm, show 4 * (n : ℝ) + 2 = ((4 * n + 2 : ℤ) : ℝ) by push_cast; ring, Real.rpow_intCast]
    exact zpow_ne_zero _ ht0
  generalize (a + b * t ^ 4) ^ (4⁻¹ : ℝ) = R at hR ⊢
  generalize t ^ m = T at hT ⊢
  have hq := hQ0.ne'
  have hq' : t ^ 4 * b + a ≠ 0 := by rw [mul_comm, add_comm]; exact hq
  field_simp
  linear_combination (-(4 + 4 * m)) * mul_inv_cancel₀ hq'

/-- 1.2.2.3 #22, recurrence for `(d + e x²) (a + c x⁴)^p` with `p > 0` a half-integer. -/
theorem rubi1223r22_holdsF_real : Rubi.Section1_2_2_3.rubi1223r22.HoldsF .real := by
  have K := PowerCalc.real
  change AntiderivRecHoldsF Interp.real PowerExt.real "x" Rubi.Section1_2_2_3.rubi1223r22.conditions
    Rubi.Section1_2_2_3.rubi1223r22.body Rubi.Section1_2_2_3.rubi1223r22.result
      Rubi.Section1_2_2_3.rubi1223r22.integrals
  intro env hcs t hF
  simp [Rubi.Section1_2_2_3.rubi1223r22, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "p" = p at *
  simp only [K.pow_neg_one, K.pow_two, pow_r, def_r, four] at *
  obtain ⟨-, hp, -, hni, -⟩ := hcs
  have hp : 0 < p := hp
  have hQ : ∀ᶠ v in 𝓝 t, 0 < a + c * v ^ 4 :=
    hF.mono fun v h => h.resolve_right fun ⟨_, k, hk⟩ => hni k ((Interp.real.toInt?_eq _ _).2 hk)
  have hQ0 := hQ.self_of_nhds
  have k1 : 4 * p + 1 ≠ 0 := ne_of_gt (by linarith)
  have k3 : 4 * p + 3 ≠ 0 := ne_of_gt (by linarith)
  refine ⟨hQ.mono fun v h => Or.inl h,
    fun Φ i1 => ⟨⟨hQ.mono fun v h => Or.inl h, Or.inl ⟨k1, k3⟩⟩, ?_⟩⟩
  have dP := (hasDerivAt_id' t).mul (((hasDerivAt_pow 2 t).const_mul (e * (4 * p + 1))).const_add
    (d * (4 * p + 3)))
  have dQ := ((hasDerivAt_pow 4 t).const_mul c).const_add a
  have dQp := dQ.rpow_const (p := p) (Or.inl hQ0.ne')
  have main := ((dP.mul dQp).mul_const ((4 * p + 1) * (4 * p + 3))⁻¹).add
    (i1.const_mul (2 * p * ((4 * p + 1) * (4 * p + 3))⁻¹))
  refine main.congr_deriv ?_
  have e1 : (a + c * t ^ 4) ^ p = (a + c * t ^ 4) ^ (p - 1) * (a + c * t ^ 4) := by
    rw [Real.rpow_sub_one hQ0.ne']
    field_simp
  simp only [Pi.mul_apply]
  rw [show p + -1 = p - 1 by ring, e1]
  generalize (a + c * t ^ 4) ^ (p - 1) = V
  field_simp
  push_cast
  ring

end OSR.Rubi.Section1StatedQuarticPowers
