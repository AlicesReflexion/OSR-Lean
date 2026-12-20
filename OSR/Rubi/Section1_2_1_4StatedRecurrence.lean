module

public import OSR.FractionalPower.Functions
public import OSR.Rubi.Stated.Section1_2_1_4List

@[expose] public section

/-! # RUBI 1.2.1.4: recurrences with square roots, mechanically stated rules

Proofs over `ℝ` under `fractional_powers/1` of rules stated in
`OSR/Rubi/Stated/Section1_2_1_4List.lean`: recurrences with two square roots, partial fractions
and a product of two linear factors. -/

namespace OSR.Rubi.Section1_2_1_4StatedRecurrence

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

/-- A local minimum with value `0` has derivative `0`. -/
private theorem deriv_of_min {q : ℝ → ℝ} {q' t : ℝ} (h : ∀ᶠ x in 𝓝 t, 0 ≤ q x)
    (h0 : q t = 0) (hq : HasDerivAt q q' t) : q' = 0 :=
  IsLocalMin.hasDerivAt_eq_zero (h.mono fun x hx => by rw [h0]; exact hx) hq

private theorem quad_deriv (a b c t : ℝ) :
    HasDerivAt (fun v => a + b * v + c * v ^ 2) (b + 2 * c * t) t := by
  refine ((((hasDerivAt_id t).const_mul b).const_add a).fun_add
    ((hasDerivAt_pow 2 t).const_mul c)).congr_deriv ?_
  norm_num
  ring

private theorem quad_deriv' (a c t : ℝ) :
    HasDerivAt (fun v => a + c * v ^ 2) (2 * c * t) t := by
  refine (((hasDerivAt_pow 2 t).const_mul c).const_add a).congr_deriv ?_
  norm_num
  ring

private theorem lin_deriv (f g t : ℝ) : HasDerivAt (fun v => f + g * v) g t :=
  (((hasDerivAt_id t).const_mul g).const_add f).congr_deriv (mul_one g)

private theorem quad_pos {a b c t : ℝ} (hd : ¬b ^ 2 + -(4 * a * c) = 0)
    (h : ∀ᶠ x in 𝓝 t, 0 ≤ a + b * x + c * x ^ 2) : ∀ᶠ x in 𝓝 t, 0 < a + b * x + c * x ^ 2 := by
  refine h.eventually_nhds.mono fun x hx => lt_of_le_of_ne hx.self_of_nhds fun h0 => hd ?_
  have h1 := deriv_of_min hx h0.symm (quad_deriv a b c x)
  linear_combination (b + 2 * c * x) * h1 + 4 * c * h0

private theorem lin_pos {d e f g t : ℝ} (hd : ¬e * f + -(d * g) = 0)
    (h : ∀ᶠ x in 𝓝 t, 0 ≤ f + g * x) : ∀ᶠ x in 𝓝 t, 0 < f + g * x := by
  refine h.eventually_nhds.mono fun x hx => lt_of_le_of_ne hx.self_of_nhds fun h0 => hd ?_
  have h1 := deriv_of_min hx h0.symm (lin_deriv f g x)
  linear_combination (-d - e * x) * h1 - e * h0

private theorem pow_succ_r {u : ℝ} (m : ℝ) (hu : u ≠ 0) :
    PowerExt.real.pow u (m + 1) = PowerExt.real.pow u m * u := by
  change u ^ (m + 1) = u ^ m * u
  exact Real.rpow_add_one hu m

private theorem def_succ {u m : ℝ} (h : 0 < u ∨ u ≠ 0 ∧ ∃ k : ℤ, m = k) :
    0 < u ∨ u ≠ 0 ∧ ∃ k : ℤ, m + 1 = k :=
  h.imp_right fun ⟨h0, k, hk⟩ => ⟨h0, k + 1, by rw [hk]; push_cast; ring⟩

private theorem rec_deriv {d e f g m t q' : ℝ} {q : ℝ → ℝ}
    (hu : 0 < d + e * t ∨ d + e * t ≠ 0 ∧ ∃ k : ℤ, m = k) (hf : 0 < f + g * t) (hq : 0 < q t)
    (h : HasDerivAt q q' t) :
    HasDerivAt (fun v => PowerExt.real.pow (d + e * v) (m + 1) * √(f + g * v) * √(q v))
      (PowerExt.real.pow (d + e * t) m * (√(f + g * t) * √(q t))⁻¹ * 2⁻¹ *
        (2 * (m + 1) * e * (f + g * t) * q t +
          (d + e * t) * (g * q t + (f + g * t) * q'))) t := by
  have u0 : d + e * t ≠ 0 := hu.elim (fun h => h.ne') fun h => h.1
  have hp : HasDerivAt (fun v => PowerExt.real.pow (d + e * v) (m + 1))
      ((m + 1) * PowerExt.real.pow (d + e * t) m * e) t := by
    have h1 : HasDerivAt (fun v : ℝ => (d + e * v) ^ (m + 1))
        (e * (m + 1) * (d + e * t) ^ (m + 1 - 1)) t :=
      (lin_deriv d e t).rpow_const (Or.inl u0)
    refine h1.congr_deriv ?_
    rw [add_sub_cancel_right]
    change _ = (m + 1) * (d + e * t) ^ m * e
    ring
  refine ((hp.fun_mul ((lin_deriv f g t).sqrt hf.ne')).fun_mul (h.sqrt hq.ne')).congr_deriv ?_
  rw [pow_succ_r m u0]
  have hS := Real.sq_sqrt hf.le
  have hR := Real.sq_sqrt hq.le
  have s0 := (Real.sqrt_pos.2 hf).ne'
  have r0 := (Real.sqrt_pos.2 hq).ne'
  generalize √(f + g * t) = S at *
  generalize √(q t) = R at *
  rw [← hS, ← hR]
  field_simp
  ring

/-- The base of the power `3/2` is positive where the power is defined. -/
private theorem pos_of_threehalf {u : ℝ} {r : ℤ → Prop}
    (h : (∃ n, Interp.real.toInt? (3 * 2⁻¹) = some n ∧ r n) ∨
      (0 < u ∨ u ≠ 0 ∧ ∃ k : ℤ, (3 * 2⁻¹ : ℝ) = k)) : 0 < u := by
  have hn : ∀ n : ℤ, (3 * 2⁻¹ : ℝ) ≠ n := by
    intro n hn
    have h2 : (3 : ℝ) = 2 * n := by linarith
    have h3 : (3 : ℤ) = 2 * n := by exact_mod_cast h2
    omega
  rcases h with ⟨n, h, -⟩ | h | ⟨-, k, hk⟩
  · exact absurd ((Interp.real.toInt?_eq _ _).1 h) (hn n)
  · exact h
  · exact absurd hk (hn k)

private theorem threehalf {u : ℝ} (h : 0 < u) :
    PowerExt.real.pow u (3 * 2⁻¹) = u * √u := by
  change u ^ (3 * 2⁻¹ : ℝ) = u * √u
  rw [show (3 * 2⁻¹ : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add h, Real.rpow_one,
    Real.sqrt_eq_rpow]

private theorem mul_pow_r {u v m : ℝ} (hu : 0 < u ∨ u ≠ 0 ∧ ∃ k : ℤ, m = k)
    (hv : 0 < v ∨ v ≠ 0 ∧ ∃ k : ℤ, m = k) :
    (0 < u * v ∨ u * v ≠ 0 ∧ ∃ k : ℤ, m = k) ∧
    PowerExt.real.pow (u * v) m = PowerExt.real.pow u m * PowerExt.real.pow v m := by
  change _ ∧ (u * v) ^ m = u ^ m * v ^ m
  have hz : ∀ k : ℤ, m = k → (u * v) ^ m = u ^ m * v ^ m := by
    rintro k rfl
    simp only [Real.rpow_intCast, mul_zpow]
  rcases hu with hu | ⟨hu, k, hk⟩
  · rcases hv with hv | ⟨hv, k, hk⟩
    · exact ⟨Or.inl (mul_pos hu hv), Real.mul_rpow hu.le hv.le⟩
    · exact ⟨Or.inr ⟨mul_ne_zero hu.ne' hv, k, hk⟩, hz k hk⟩
  · exact ⟨Or.inr ⟨mul_ne_zero hu (hv.elim (fun h => h.ne') fun h => h.1), k, hk⟩, hz k hk⟩

/-- 1.2.1.4 #51: the two linear factors multiply to `d f + e g x²`. -/
theorem rubi1214r51_holdsF_real : Rubi.Section1_2_1_4List.rubi1214r51.HoldsF .real := by
  have K := PowerCalc.real
  change AntiderivRecHoldsF Interp.real PowerExt.real "x"
    Rubi.Section1_2_1_4List.rubi1214r51.conditions
    Rubi.Section1_2_1_4List.rubi1214r51.body Rubi.Section1_2_1_4List.rubi1214r51.result
      Rubi.Section1_2_1_4List.rubi1214r51.integrals
  intro env hcs t hF
  simp [Rubi.Section1_2_1_4List.rubi1214r51, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "g" = g, env "m" = m, env "n" = n, env "p" = p at *
  simp only [K.pow_two] at *
  simp only [def_r, lt_r] at *
  obtain ⟨⟨h1, h2⟩, h3⟩ := hF
  obtain ⟨hmn, hE, -, -⟩ := hcs
  obtain rfl : m = n := by linarith
  have he : ∀ x : ℝ, d * f + e * g * x ^ 2 = (d + e * x) * (f + g * x) := by
    intro x
    linear_combination -x * hE
  refine ⟨⟨?_, h3⟩, fun Φ i => i.congr_deriv ?_⟩
  · filter_upwards [h1, h2] with x h h'
    rw [he]
    exact (mul_pow_r h h').1
  rw [he, (mul_pow_r h1.self_of_nhds h2.self_of_nhds).2]

/-- 1.2.1.4 #52: the two linear factors multiply to `d f + e g x²`. -/
theorem rubi1214r52_holdsF_real : Rubi.Section1_2_1_4List.rubi1214r52.HoldsF .real := by
  have K := PowerCalc.real
  change AntiderivRecHoldsF Interp.real PowerExt.real "x"
    Rubi.Section1_2_1_4List.rubi1214r52.conditions
    Rubi.Section1_2_1_4List.rubi1214r52.body Rubi.Section1_2_1_4List.rubi1214r52.result
      Rubi.Section1_2_1_4List.rubi1214r52.integrals
  intro env hcs t hF
  simp [Rubi.Section1_2_1_4List.rubi1214r52, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "g" = g, env
    "m" = m, env "n" = n, env "p" = p at *
  simp only [K.pow_two] at *
  simp only [def_r, lt_r] at *
  obtain ⟨⟨h1, h2⟩, h3⟩ := hF
  obtain ⟨hmn, hE, -, -⟩ := hcs
  obtain rfl : m = n := by linarith
  have he : ∀ x : ℝ, d * f + e * g * x ^ 2 = (d + e * x) * (f + g * x) := by
    intro x
    linear_combination -x * hE
  refine ⟨⟨?_, h3⟩, fun Φ i => i.congr_deriv ?_⟩
  · filter_upwards [h1, h2] with x h h'
    rw [he]
    exact (mul_pow_r h h').1
  rw [he, (mul_pow_r h1.self_of_nhds h2.self_of_nhds).2]

/-- 1.2.1.4 #84: partial fractions in the linear factors. -/
theorem rubi1214r84_holdsF_real : Rubi.Section1_2_1_4List.rubi1214r84.HoldsF .real := by
  have K := PowerCalc.real
  change AntiderivRecHoldsF Interp.real PowerExt.real "x"
    Rubi.Section1_2_1_4List.rubi1214r84.conditions
    Rubi.Section1_2_1_4List.rubi1214r84.body Rubi.Section1_2_1_4List.rubi1214r84.result
      Rubi.Section1_2_1_4List.rubi1214r84.integrals
  intro env hcs t hF
  simp [Rubi.Section1_2_1_4List.rubi1214r84, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "g" = g at *
  simp only [K.pow_neg_one, K.pow_two] at *
  simp only [def_r, root_r, rootDef_r] at *
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hF
  obtain ⟨hX, -, -⟩ := hcs
  have hu : ∀ᶠ x in 𝓝 t, 0 < d + e * x := h1.mono fun x h => pos_of_threehalf h
  have hn := h4.mono fun x h => mul_ne_zero_iff.1 (ne_of
    (fun h => mul_ne_zero (mul_ne_zero h.1.1 h.1.2) h.2) h)
  refine ⟨⟨⟨⟨⟨hu.mono fun x h => h.le, h2⟩, h3⟩, ?_⟩, h2, ⟨h1, h3⟩, hn.mono fun x h =>
    Or.inl ⟨(mul_ne_zero_iff.1 h.1).1, h.2⟩⟩, fun Φ i1 i2 => ⟨Or.inl hX, ?_⟩⟩
  · filter_upwards [hu, hn] with x h h'
    exact Or.inl ⟨⟨(Real.sqrt_pos.2 h).ne', (mul_ne_zero_iff.1 h'.1).2⟩, h'.2⟩
  refine ((i1.const_mul _).fun_neg.fun_add (i2.const_mul _)).congr_deriv ?_
  have u0 := hu.self_of_nhds
  have t0 := (Real.sqrt_pos.2 u0).ne'
  obtain ⟨n1, r0⟩ := hn.self_of_nhds
  have s0 := (mul_ne_zero_iff.1 n1).2
  have hS := Real.sq_sqrt h2.self_of_nhds
  rw [threehalf u0]
  have u1 := u0.ne'
  generalize hY : e * f + -(d * g) = Y at *
  have hk : Y = e * √(f + g * t) ^ 2 - g * (d + e * t) := by
    rw [hS]
    linear_combination -hY
  generalize √(f + g * t) = S at *
  generalize √(d + e * t) = V at *
  generalize √(a + b * t + c * t ^ 2) = R at *
  generalize d + e * t = U at *
  field_simp
  linear_combination -hk

/-- 1.2.1.4 #85: partial fractions in the linear factors. -/
theorem rubi1214r85_holdsF_real : Rubi.Section1_2_1_4List.rubi1214r85.HoldsF .real := by
  have K := PowerCalc.real
  change AntiderivRecHoldsF Interp.real PowerExt.real "x"
    Rubi.Section1_2_1_4List.rubi1214r85.conditions
    Rubi.Section1_2_1_4List.rubi1214r85.body Rubi.Section1_2_1_4List.rubi1214r85.result
      Rubi.Section1_2_1_4List.rubi1214r85.integrals
  intro env hcs t hF
  simp [Rubi.Section1_2_1_4List.rubi1214r85, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "g" = g at *
  simp only [K.pow_neg_one, K.pow_two] at *
  simp only [def_r, root_r, rootDef_r] at *
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hF
  obtain ⟨hX, -⟩ := hcs
  have hu : ∀ᶠ x in 𝓝 t, 0 < d + e * x := h1.mono fun x h => pos_of_threehalf h
  have hn := h4.mono fun x h => mul_ne_zero_iff.1 (ne_of
    (fun h => mul_ne_zero (mul_ne_zero h.1.1 h.1.2) h.2) h)
  refine ⟨⟨⟨⟨⟨hu.mono fun x h => h.le, h2⟩, h3⟩, ?_⟩, h2, ⟨h1, h3⟩, hn.mono fun x h =>
    Or.inl ⟨(mul_ne_zero_iff.1 h.1).1, h.2⟩⟩, fun Φ i1 i2 => ⟨Or.inl hX, ?_⟩⟩
  · filter_upwards [hu, hn] with x h h'
    exact Or.inl ⟨⟨(Real.sqrt_pos.2 h).ne', (mul_ne_zero_iff.1 h'.1).2⟩, h'.2⟩
  refine ((i1.const_mul _).fun_neg.fun_add (i2.const_mul _)).congr_deriv ?_
  have u0 := hu.self_of_nhds
  have t0 := (Real.sqrt_pos.2 u0).ne'
  obtain ⟨n1, r0⟩ := hn.self_of_nhds
  have s0 := (mul_ne_zero_iff.1 n1).2
  have hS := Real.sq_sqrt h2.self_of_nhds
  rw [threehalf u0]
  have u1 := u0.ne'
  generalize hY : e * f + -(d * g) = Y at *
  have hk : Y = e * √(f + g * t) ^ 2 - g * (d + e * t) := by
    rw [hS]
    linear_combination -hY
  generalize √(f + g * t) = S at *
  generalize √(d + e * t) = V at *
  generalize √(a + c * t ^ 2) = R at *
  generalize d + e * t = U at *
  field_simp
  linear_combination -hk

/-- 1.2.1.4 #76: lowering the power of the linear factor. -/
theorem rubi1214r76_holdsF_real : Rubi.Section1_2_1_4List.rubi1214r76.HoldsF .real := by
  have K := PowerCalc.real
  change AntiderivRecHoldsF Interp.real PowerExt.real "x"
    Rubi.Section1_2_1_4List.rubi1214r76.conditions
    Rubi.Section1_2_1_4List.rubi1214r76.body Rubi.Section1_2_1_4List.rubi1214r76.result
      Rubi.Section1_2_1_4List.rubi1214r76.integrals
  intro env hcs t hF
  simp [Rubi.Section1_2_1_4List.rubi1214r76, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "g" = g, env "m" = m at *
  simp only [K.pow_neg_one, K.pow_two] at *
  simp only [def_r, lt_r, root_r, rootDef_r] at *
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hF
  obtain ⟨hX, hD, -, -, hm⟩ := hcs
  have m0 : m + 1 ≠ 0 := by
    intro h
    linarith
  have hF : ∀ᶠ x in 𝓝 t, 0 < f + g * x := h3.mp (h4.mono fun x h h' =>
    lt_of_le_of_ne h' fun h0 => ne_of id h (by rw [← h0, Real.sqrt_zero]))
  have hQ := quad_pos hD h2
  have hu' := h1.mono fun x h => def_succ h
  have hp := hF.and hQ
  refine ⟨⟨hu', ⟨hF.mono fun x h => h.le, hQ.mono fun x h => h.le⟩, hp.mono fun x h =>
    Or.inl ⟨(Real.sqrt_pos.2 h.1).ne', (Real.sqrt_pos.2 h.2).ne'⟩⟩, fun Φ i =>
    ⟨⟨⟨⟨⟨hu', hF.mono fun x h => h.le⟩, hQ.mono fun x h => h.le⟩, Or.inl ⟨m0, hX⟩⟩, Or.inl
      ⟨m0, hX⟩⟩, ?_⟩⟩
  have f0 := hF.self_of_nhds
  have q0 := hQ.self_of_nhds
  have hu := h1.self_of_nhds
  have u0 : d + e * t ≠ 0 := hu.elim (fun h => h.ne') fun h => h.1
  have hd := rec_deriv hu f0 q0 (quad_deriv a b c t)
  refine ((hd.mul_const _).fun_add (i.const_mul _).fun_neg).congr_deriv ?_
  rw [pow_succ_r m u0]
  have y0 := mul_ne_zero m0 hX
  have key : 1 * (2 * (m + 1) * e * (f + g * t) * (a + b * t + c * t ^ 2) +
      (d + e * t) * (g * (a + b * t + c * t ^ 2) + (f + g * t) * (b + 2 * c * t))) - (d + e * t) *
        (b * f + a * g * (2 * m + 3) + 2 * (c * f + b * g * (m + 2)) * t + c * g * (2 * m + 5) * t
        ^ 2) =
      2 * ((m + 1) * (e * f + -(d * g))) * (a + b * t + c * t ^ 2) := by
    ring
  have hS := Real.sq_sqrt f0.le
  have hR := Real.sq_sqrt q0.le
  have s0 := (Real.sqrt_pos.2 f0).ne'
  have r0 := (Real.sqrt_pos.2 q0).ne'
  have hy : 2 * (m + 1) * (e * f + -(d * g)) = 2 * ((m + 1) * (e * f + -(d * g))) := by ring
  rw [hy]
  clear hd i hy
  generalize (m + 1) * (e * f + -(d * g)) = z at *
  generalize √(f + g * t) = S at *
  generalize √(a + b * t + c * t ^ 2) = R at *
  trans PowerExt.real.pow (d + e * t) m * (S * R)⁻¹ * (2 * z)⁻¹ *
    (1 * (2 * (m + 1) * e * (f + g * t) * (a + b * t + c * t ^ 2) +
      (d + e * t) * (g * (a + b * t + c * t ^ 2) + (f + g * t) * (b + 2 * c * t))) - (d + e * t) *
        (b * f + a * g * (2 * m + 3) + 2 * (c * f + b * g * (m + 2)) * t + c * g * (2 * m + 5) * t
        ^ 2))
  · ring
  rw [key]
  rw [← hR]
  field_simp

/-- 1.2.1.4 #92: lowering the power of the linear factor. -/
theorem rubi1214r92_holdsF_real : Rubi.Section1_2_1_4List.rubi1214r92.HoldsF .real := by
  have K := PowerCalc.real
  change AntiderivRecHoldsF Interp.real PowerExt.real "x"
    Rubi.Section1_2_1_4List.rubi1214r92.conditions
    Rubi.Section1_2_1_4List.rubi1214r92.body Rubi.Section1_2_1_4List.rubi1214r92.result
      Rubi.Section1_2_1_4List.rubi1214r92.integrals
  intro env hcs t hF
  simp [Rubi.Section1_2_1_4List.rubi1214r92, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "g" = g, env "m" = m at *
  simp only [K.pow_neg_one, K.pow_two] at *
  simp only [def_r, lt_r, root_r, rootDef_r] at *
  obtain ⟨⟨h1, h3⟩, h2, h4⟩ := hF
  obtain ⟨hX, -, hN, -, hm⟩ := hcs
  have m0 : m + 1 ≠ 0 := by
    intro h
    rcases hm with hm | hm <;> linarith
  have hF := lin_pos hX h3
  have hQ : ∀ᶠ x in 𝓝 t, 0 < a + b * x + c * x ^ 2 := h4.mono fun x h => Real.sqrt_pos.1
    (lt_of_le_of_ne (Real.sqrt_nonneg _) (ne_of id h).symm)
  have hu' := h1.mono fun x h => def_succ h
  have hp := hF.and hQ
  refine ⟨⟨hu', ⟨hF.mono fun x h => h.le, hQ.mono fun x h => h.le⟩, hp.mono fun x h =>
    Or.inl ⟨(Real.sqrt_pos.2 h.1).ne', (Real.sqrt_pos.2 h.2).ne'⟩⟩, fun Φ i =>
    ⟨⟨⟨⟨⟨hu', hF.mono fun x h => h.le⟩, hQ.mono fun x h => h.le⟩, Or.inl ⟨m0, hN⟩⟩, Or.inl
      ⟨m0, hN⟩⟩, ?_⟩⟩
  have f0 := hF.self_of_nhds
  have q0 := hQ.self_of_nhds
  have hu := h1.self_of_nhds
  have u0 : d + e * t ≠ 0 := hu.elim (fun h => h.ne') fun h => h.1
  have hd := rec_deriv hu f0 q0 (quad_deriv a b c t)
  refine HasDerivAt.congr_of_eventuallyEq ((((hd.const_mul e).mul_const
    ((m + 1) * (c * d ^ 2 + -(b * d * e) + a * e ^ 2))⁻¹).fun_add
    (i.const_mul (2 * (m + 1) * (c * d ^ 2 + -(b * d * e) + a * e ^ 2))⁻¹)).congr_deriv ?_)
      (.of_forall fun v => by ring)
  rw [pow_succ_r m u0]
  have y0 := mul_ne_zero m0 hN
  have key : e * (2 * (m + 1) * e * (f + g * t) * (a + b * t + c * t ^ 2) +
      (d + e * t) * (g * (a + b * t + c * t ^ 2) + (f + g * t) * (b + 2 * c * t))) + (d + e * t) *
        (2 * c * d * f * (m + 1) + -(e * (a * g + b * f * (2 * m + 3))) +
        -(2 * (b * e * g * (2 + m) + -(c * (d * g * (m + 1) + -(e * f * (m + 2))))) * t) +
        -(c * e * g * (2 * m + 5) * t ^ 2)) =
      2 * ((m + 1) * (c * d ^ 2 + -(b * d * e) + a * e ^ 2)) * (f + g * t) := by
    ring
  have hS := Real.sq_sqrt f0.le
  have hR := Real.sq_sqrt q0.le
  have s0 := (Real.sqrt_pos.2 f0).ne'
  have r0 := (Real.sqrt_pos.2 q0).ne'
  have hy : 2 * (m + 1) * (c * d ^ 2 + -(b * d * e) + a * e ^ 2) = 2 *
    ((m + 1) * (c * d ^ 2 + -(b * d * e) + a * e ^ 2)) := by ring
  rw [hy]
  clear hd i hy
  generalize (m + 1) * (c * d ^ 2 + -(b * d * e) + a * e ^ 2) = z at *
  generalize √(f + g * t) = S at *
  generalize √(a + b * t + c * t ^ 2) = R at *
  trans PowerExt.real.pow (d + e * t) m * (S * R)⁻¹ * (2 * z)⁻¹ *
    (e * (2 * (m + 1) * e * (f + g * t) * (a + b * t + c * t ^ 2) +
      (d + e * t) * (g * (a + b * t + c * t ^ 2) + (f + g * t) * (b + 2 * c * t))) + (d + e * t) *
        (2 * c * d * f * (m + 1) + -(e * (a * g + b * f * (2 * m + 3))) +
        -(2 * (b * e * g * (2 + m) + -(c * (d * g * (m + 1) + -(e * f * (m + 2))))) * t) +
        -(c * e * g * (2 * m + 5) * t ^ 2)))
  · ring
  rw [key]
  rw [← hS]
  field_simp

/-- 1.2.1.4 #93: lowering the power of the linear factor. -/
theorem rubi1214r93_holdsF_real : Rubi.Section1_2_1_4List.rubi1214r93.HoldsF .real := by
  have K := PowerCalc.real
  change AntiderivRecHoldsF Interp.real PowerExt.real "x"
    Rubi.Section1_2_1_4List.rubi1214r93.conditions
    Rubi.Section1_2_1_4List.rubi1214r93.body Rubi.Section1_2_1_4List.rubi1214r93.result
      Rubi.Section1_2_1_4List.rubi1214r93.integrals
  intro env hcs t hF
  simp [Rubi.Section1_2_1_4List.rubi1214r93, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "g" = g, env
    "m" = m at *
  simp only [K.pow_neg_one, K.pow_two] at *
  simp only [def_r, lt_r, root_r, rootDef_r] at *
  obtain ⟨⟨h1, h3⟩, h2, h4⟩ := hF
  obtain ⟨hX, hN, -, hm⟩ := hcs
  have m0 : m + 1 ≠ 0 := by
    intro h
    rcases hm with hm | hm <;> linarith
  have hF := lin_pos hX h3
  have hQ : ∀ᶠ x in 𝓝 t, 0 < a + c * x ^ 2 := h4.mono fun x h => Real.sqrt_pos.1
    (lt_of_le_of_ne (Real.sqrt_nonneg _) (ne_of id h).symm)
  have hu' := h1.mono fun x h => def_succ h
  have hp := hF.and hQ
  refine ⟨⟨hu', ⟨hF.mono fun x h => h.le, hQ.mono fun x h => h.le⟩, hp.mono fun x h =>
    Or.inl ⟨(Real.sqrt_pos.2 h.1).ne', (Real.sqrt_pos.2 h.2).ne'⟩⟩, fun Φ i =>
    ⟨⟨⟨⟨⟨hu', hF.mono fun x h => h.le⟩, hQ.mono fun x h => h.le⟩, Or.inl ⟨m0, hN⟩⟩, Or.inl
      ⟨m0, hN⟩⟩, ?_⟩⟩
  have f0 := hF.self_of_nhds
  have q0 := hQ.self_of_nhds
  have hu := h1.self_of_nhds
  have u0 : d + e * t ≠ 0 := hu.elim (fun h => h.ne') fun h => h.1
  have hd := rec_deriv hu f0 q0 (quad_deriv' a c t)
  refine HasDerivAt.congr_of_eventuallyEq ((((hd.const_mul e).mul_const
    ((m + 1) * (c * d ^ 2 + a * e ^ 2))⁻¹).fun_add
    (i.const_mul (2 * (m + 1) * (c * d ^ 2 + a * e ^ 2))⁻¹)).congr_deriv ?_)
      (.of_forall fun v => by ring)
  rw [pow_succ_r m u0]
  have y0 := mul_ne_zero m0 hN
  have key : e * (2 * (m + 1) * e * (f + g * t) * (a + c * t ^ 2) +
      (d + e * t) * (g * (a + c * t ^ 2) + (f + g * t) * (2 * c * t))) + (d + e * t) *
        (2 * c * d * f * (m + 1) + -(e * a * g) + 2 * c * (d * g * (m + 1) + -(e * f * (m + 2))) *
        t + -(c * e * g * (2 * m + 5) * t ^ 2)) =
      2 * ((m + 1) * (c * d ^ 2 + a * e ^ 2)) * (f + g * t) := by
    ring
  have hS := Real.sq_sqrt f0.le
  have hR := Real.sq_sqrt q0.le
  have s0 := (Real.sqrt_pos.2 f0).ne'
  have r0 := (Real.sqrt_pos.2 q0).ne'
  have hy : 2 * (m + 1) * (c * d ^ 2 + a * e ^ 2) = 2 * ((m + 1) * (c * d ^ 2 + a * e ^ 2)) := by
    ring
  rw [hy]
  clear hd i hy
  generalize (m + 1) * (c * d ^ 2 + a * e ^ 2) = z at *
  generalize √(f + g * t) = S at *
  generalize √(a + c * t ^ 2) = R at *
  trans PowerExt.real.pow (d + e * t) m * (S * R)⁻¹ * (2 * z)⁻¹ *
    (e * (2 * (m + 1) * e * (f + g * t) * (a + c * t ^ 2) +
      (d + e * t) * (g * (a + c * t ^ 2) + (f + g * t) * (2 * c * t))) + (d + e * t) *
        (2 * c * d * f * (m + 1) + -(e * a * g) + 2 * c * (d * g * (m + 1) + -(e * f * (m + 2))) *
        t + -(c * e * g * (2 * m + 5) * t ^ 2)))
  · ring
  rw [key]
  rw [← hS]
  field_simp

/-- 1.2.1.4 #86: lowering the power of the linear factor. -/
theorem rubi1214r86_holdsF_real : Rubi.Section1_2_1_4List.rubi1214r86.HoldsF .real := by
  have K := PowerCalc.real
  change AntiderivRecHoldsF Interp.real PowerExt.real "x"
    Rubi.Section1_2_1_4List.rubi1214r86.conditions
    Rubi.Section1_2_1_4List.rubi1214r86.body Rubi.Section1_2_1_4List.rubi1214r86.result
      Rubi.Section1_2_1_4List.rubi1214r86.integrals
  intro env hcs t hF
  simp [Rubi.Section1_2_1_4List.rubi1214r86, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "g" = g, env "m" = m at *
  simp only [K.pow_neg_one, K.pow_two] at *
  simp only [def_r, lt_r, root_r, rootDef_r] at *
  obtain ⟨h1, ⟨h3, h2⟩, h4⟩ := hF
  obtain ⟨hX, -, hN, -, hm⟩ := hcs
  have m0 : m + 1 ≠ 0 := by
    intro h
    rcases hm with hm | hm <;> linarith
  have hn := h4.mono fun x h => mul_ne_zero_iff.1 (ne_of (fun h => mul_ne_zero h.1 h.2) h)
  have hF : ∀ᶠ x in 𝓝 t, 0 < f + g * x := hn.mono fun x h => Real.sqrt_pos.1
    (lt_of_le_of_ne (Real.sqrt_nonneg _) h.1.symm)
  have hQ : ∀ᶠ x in 𝓝 t, 0 < a + b * x + c * x ^ 2 := hn.mono fun x h => Real.sqrt_pos.1
    (lt_of_le_of_ne (Real.sqrt_nonneg _) h.2.symm)
  have hu' := h1.mono fun x h => def_succ h
  have hp := hF.and hQ
  refine ⟨⟨hu', ⟨hF.mono fun x h => h.le, hQ.mono fun x h => h.le⟩, hp.mono fun x h =>
    Or.inl ⟨(Real.sqrt_pos.2 h.1).ne', (Real.sqrt_pos.2 h.2).ne'⟩⟩, fun Φ i =>
    ⟨⟨⟨⟨⟨hu', hF.mono fun x h => h.le⟩, hQ.mono fun x h => h.le⟩, Or.inl ⟨⟨m0, hX⟩, hN⟩⟩, Or.inl
      ⟨⟨m0, hX⟩, hN⟩⟩, ?_⟩⟩
  have f0 := hF.self_of_nhds
  have q0 := hQ.self_of_nhds
  have hu := h1.self_of_nhds
  have u0 : d + e * t ≠ 0 := hu.elim (fun h => h.ne') fun h => h.1
  have hd := rec_deriv hu f0 q0 (quad_deriv a b c t)
  refine HasDerivAt.congr_of_eventuallyEq ((((hd.const_mul (e ^ 2)).mul_const
    ((m + 1) * (e * f + -(d * g)) * (c * d ^ 2 + -(b * d * e) + a * e ^ 2))⁻¹).fun_add
    (i.const_mul (2 * (m + 1) * (e * f + -(d * g)) * (c * d ^ 2 + -(b * d * e) + a * e ^
      2))⁻¹)).congr_deriv ?_) (.of_forall fun v => by ring)
  rw [pow_succ_r m u0]
  have y0 := mul_ne_zero (mul_ne_zero m0 hX) hN
  have key : e ^ 2 * (2 * (m + 1) * e * (f + g * t) * (a + b * t + c * t ^ 2) +
      (d + e * t) * (g * (a + b * t + c * t ^ 2) + (f + g * t) * (b + 2 * c * t))) + (d + e * t) *
        (2 * d * (c * e * f + -(c * d * g) + b * e * g) * (m + 1) +
        -(e ^ 2 * (b * f + a * g) * (2 * m + 3)) + 2 * e *
        (c * d * g * (m + 1) + -(e * (c * f + b * g) * (m + 2))) * t +
        -(c * e ^ 2 * g * (2 * m + 5) * t ^ 2)) =
      2 * ((m + 1) * (e * f + -(d * g)) * (c * d ^ 2 + -(b * d * e) + a * e ^ 2)) * (1) := by
    ring
  have hS := Real.sq_sqrt f0.le
  have hR := Real.sq_sqrt q0.le
  have s0 := (Real.sqrt_pos.2 f0).ne'
  have r0 := (Real.sqrt_pos.2 q0).ne'
  have hy : 2 * (m + 1) * (e * f + -(d * g)) * (c * d ^ 2 + -(b * d * e) + a * e ^ 2) = 2 *
    ((m + 1) * (e * f + -(d * g)) * (c * d ^ 2 + -(b * d * e) + a * e ^ 2)) := by ring
  rw [hy]
  clear hd i hy
  generalize (m + 1) * (e * f + -(d * g)) * (c * d ^ 2 + -(b * d * e) + a * e ^ 2) = z at *
  generalize √(f + g * t) = S at *
  generalize √(a + b * t + c * t ^ 2) = R at *
  trans PowerExt.real.pow (d + e * t) m * (S * R)⁻¹ * (2 * z)⁻¹ *
    (e ^ 2 * (2 * (m + 1) * e * (f + g * t) * (a + b * t + c * t ^ 2) +
      (d + e * t) * (g * (a + b * t + c * t ^ 2) + (f + g * t) * (b + 2 * c * t))) + (d + e * t) *
        (2 * d * (c * e * f + -(c * d * g) + b * e * g) * (m + 1) +
        -(e ^ 2 * (b * f + a * g) * (2 * m + 3)) + 2 * e *
        (c * d * g * (m + 1) + -(e * (c * f + b * g) * (m + 2))) * t +
        -(c * e ^ 2 * g * (2 * m + 5) * t ^ 2)))
  · ring
  rw [key]
  field_simp

/-- 1.2.1.4 #87: lowering the power of the linear factor. -/
theorem rubi1214r87_holdsF_real : Rubi.Section1_2_1_4List.rubi1214r87.HoldsF .real := by
  have K := PowerCalc.real
  change AntiderivRecHoldsF Interp.real PowerExt.real "x"
    Rubi.Section1_2_1_4List.rubi1214r87.conditions
    Rubi.Section1_2_1_4List.rubi1214r87.body Rubi.Section1_2_1_4List.rubi1214r87.result
      Rubi.Section1_2_1_4List.rubi1214r87.integrals
  intro env hcs t hF
  simp [Rubi.Section1_2_1_4List.rubi1214r87, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "g" = g, env
    "m" = m at *
  simp only [K.pow_neg_one, K.pow_two] at *
  simp only [def_r, lt_r, root_r, rootDef_r] at *
  obtain ⟨h1, ⟨h3, h2⟩, h4⟩ := hF
  obtain ⟨hX, hN, -, hm⟩ := hcs
  have m0 : m + 1 ≠ 0 := by
    intro h
    rcases hm with hm | hm <;> linarith
  have hn := h4.mono fun x h => mul_ne_zero_iff.1 (ne_of (fun h => mul_ne_zero h.1 h.2) h)
  have hF : ∀ᶠ x in 𝓝 t, 0 < f + g * x := hn.mono fun x h => Real.sqrt_pos.1
    (lt_of_le_of_ne (Real.sqrt_nonneg _) h.1.symm)
  have hQ : ∀ᶠ x in 𝓝 t, 0 < a + c * x ^ 2 := hn.mono fun x h => Real.sqrt_pos.1
    (lt_of_le_of_ne (Real.sqrt_nonneg _) h.2.symm)
  have hu' := h1.mono fun x h => def_succ h
  have hp := hF.and hQ
  refine ⟨⟨hu', ⟨hF.mono fun x h => h.le, hQ.mono fun x h => h.le⟩, hp.mono fun x h =>
    Or.inl ⟨(Real.sqrt_pos.2 h.1).ne', (Real.sqrt_pos.2 h.2).ne'⟩⟩, fun Φ i =>
    ⟨⟨⟨⟨⟨hu', hF.mono fun x h => h.le⟩, hQ.mono fun x h => h.le⟩, Or.inl ⟨⟨m0, hX⟩, hN⟩⟩, Or.inl
      ⟨⟨m0, hX⟩, hN⟩⟩, ?_⟩⟩
  have f0 := hF.self_of_nhds
  have q0 := hQ.self_of_nhds
  have hu := h1.self_of_nhds
  have u0 : d + e * t ≠ 0 := hu.elim (fun h => h.ne') fun h => h.1
  have hd := rec_deriv hu f0 q0 (quad_deriv' a c t)
  refine HasDerivAt.congr_of_eventuallyEq ((((hd.const_mul (e ^ 2)).mul_const
    ((m + 1) * (e * f + -(d * g)) * (c * d ^ 2 + a * e ^ 2))⁻¹).fun_add
    (i.const_mul (2 * (m + 1) * (e * f + -(d * g)) * (c * d ^ 2 + a * e ^ 2))⁻¹)).congr_deriv ?_)
      (.of_forall fun v => by ring)
  rw [pow_succ_r m u0]
  have y0 := mul_ne_zero (mul_ne_zero m0 hX) hN
  have key : e ^ 2 * (2 * (m + 1) * e * (f + g * t) * (a + c * t ^ 2) +
      (d + e * t) * (g * (a + c * t ^ 2) + (f + g * t) * (2 * c * t))) + (d + e * t) *
        (2 * d * (c * e * f + -(c * d * g)) * (m + 1) + -(a * e ^ 2 * g * (2 * m + 3)) + 2 * e *
        (c * d * g * (m + 1) + -(c * e * f * (m + 2))) * t +
        -(c * e ^ 2 * g * (2 * m + 5) * t ^ 2)) =
      2 * ((m + 1) * (e * f + -(d * g)) * (c * d ^ 2 + a * e ^ 2)) * (1) := by
    ring
  have hS := Real.sq_sqrt f0.le
  have hR := Real.sq_sqrt q0.le
  have s0 := (Real.sqrt_pos.2 f0).ne'
  have r0 := (Real.sqrt_pos.2 q0).ne'
  have hy : 2 * (m + 1) * (e * f + -(d * g)) * (c * d ^ 2 + a * e ^ 2) = 2 *
    ((m + 1) * (e * f + -(d * g)) * (c * d ^ 2 + a * e ^ 2)) := by ring
  rw [hy]
  clear hd i hy
  generalize (m + 1) * (e * f + -(d * g)) * (c * d ^ 2 + a * e ^ 2) = z at *
  generalize √(f + g * t) = S at *
  generalize √(a + c * t ^ 2) = R at *
  trans PowerExt.real.pow (d + e * t) m * (S * R)⁻¹ * (2 * z)⁻¹ *
    (e ^ 2 * (2 * (m + 1) * e * (f + g * t) * (a + c * t ^ 2) +
      (d + e * t) * (g * (a + c * t ^ 2) + (f + g * t) * (2 * c * t))) + (d + e * t) *
        (2 * d * (c * e * f + -(c * d * g)) * (m + 1) + -(a * e ^ 2 * g * (2 * m + 3)) + 2 * e *
        (c * d * g * (m + 1) + -(c * e * f * (m + 2))) * t +
        -(c * e ^ 2 * g * (2 * m + 5) * t ^ 2)))
  · ring
  rw [key]
  field_simp

end OSR.Rubi.Section1_2_1_4StatedRecurrence
