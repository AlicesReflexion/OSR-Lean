module

public import OSR.FractionalPower.Functions
public import OSR.Rubi.Stated.Section5_1_4

@[expose] public section

/-! # RUBI 5.1.4: `(f x)^m (d + e x²)^p (a + b arcsin (c x))^n`, mechanically stated rules

Proofs over `ℝ` under `fractional_powers/1` of rules stated in `OSR/Rubi/Stated/`. The real `arcsin`
and `arccos` are defined on `[-1, 1]`, so an integrand defined near `x` has `-1 < c x < 1` there;
  with
`c² d + e = 0` the base `d + e x²` is `d (1 - c² x²)`, so (for `d > 0` or an integer power) its
  power is
`d^p (1 - c² x²)^p`, and the ratio of powers in each result is constant. -/

namespace OSR.Rubi.Section5_1_4StatedArcsin

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

private theorem pow_r (u p : ℝ) : PowerExt.real.pow u p = u ^ p := rfl
private theorem def_r (u p : ℝ) :
    PowerExt.real.powDefined u p ↔ 0 < u ∨ u ≠ 0 ∧ ∃ k : ℤ, p = k := Iff.rfl
private theorem as_r (u : ℝ) : Interp.real.fn .arcsin u = Real.arcsin u := rfl
private theorem ac_r (u : ℝ) : Interp.real.fn .arccos u = Real.arccos u := rfl

/-- A bound `c w ≤ 1` near `t` is strict at `t`. -/
private theorem lt_one_of_ev {c t : ℝ} (h : ∀ᶠ w in 𝓝 t, c * w ≤ 1) : c * t < 1 := by
  by_contra hn
  have hn := not_lt.1 hn
  have hc : c ≠ 0 := by
    rintro rfl
    rw [zero_mul] at hn
    linarith
  obtain ⟨ε, hε, hb⟩ := Metric.eventually_nhds_iff.mp h
  rcases lt_or_gt_of_ne hc with hneg | hpos
  · have h1 := hb (y := t - ε / 2) (by
      rw [Real.dist_eq, show t - ε / 2 - t = -(ε / 2) by ring, abs_neg, abs_of_pos (by linarith)]
      linarith)
    nlinarith
  · have h1 := hb (y := t + ε / 2) (by
      rw [Real.dist_eq, show t + ε / 2 - t = ε / 2 by ring, abs_of_pos (by linarith)]; linarith)
    nlinarith

/-- Where `arcsin (c x)` (or `arccos (c x)`) is defined near `t`, `-1 < c t < 1`. -/
private theorem mem_of_ev {c t : ℝ} (h : ∀ᶠ w in 𝓝 t, -1 ≤ c * w ∧ c * w ≤ 1) :
    -1 < c * t ∧ c * t < 1 := by
  refine ⟨?_, lt_one_of_ev (h.mono fun w hw => hw.2)⟩
  have := lt_one_of_ev (c := -c) (h.mono fun w hw => by linarith [hw.1])
  linarith

/-- `arcsin (c x)` has derivative `c / √(1 - c² x²)` where `-1 < c x < 1`. -/
private theorem arcsin_d {c t : ℝ} (h : -1 < c * t ∧ c * t < 1) :
    HasDerivAt (fun w => Real.arcsin (c * w)) (c * (√(1 + -(c ^ 2 * t ^ 2)))⁻¹) t := by
  have hA := (Real.hasDerivAt_arcsin (x := c * t) (by linarith [h.1]) (by linarith [h.2])).comp t
    ((hasDerivAt_id' t).const_mul c)
  refine hA.congr_deriv ?_
  rw [mul_pow, one_div, sub_eq_add_neg]
  ring

/-- `arccos (c x)` has derivative `-c / √(1 - c² x²)` where `-1 < c x < 1`. -/
private theorem arccos_d {c t : ℝ} (h : -1 < c * t ∧ c * t < 1) :
    HasDerivAt (fun w => Real.arccos (c * w)) (-(c * (√(1 + -(c ^ 2 * t ^ 2)))⁻¹)) t := by
  have hA := (Real.hasDerivAt_arccos (x := c * t) (by linarith [h.1]) (by linarith [h.2])).comp t
    ((hasDerivAt_id' t).const_mul c)
  refine hA.congr_deriv ?_
  rw [mul_pow, one_div, sub_eq_add_neg]
  ring

/-- `d - c² d x²` splits as `d (1 - c² x²)` under a power, for `d > 0` or an integer power, where
`1 - c² x² > 0`. -/
private theorem vsplit' {d c x p : ℝ} (hV : 0 < 1 + -(c ^ 2 * x ^ 2)) (h : 0 < d ∨ ∃ k : ℤ, p = k) :
    (d + -(c ^ 2 * d) * x ^ 2) ^ p = d ^ p * (1 + -(c ^ 2 * x ^ 2)) ^ p := by
  rw [show d + -(c ^ 2 * d) * x ^ 2 = d * (1 + -(c ^ 2 * x ^ 2)) by ring]
  rcases h with h | ⟨k, rfl⟩
  · rw [Real.mul_rpow h.le hV.le]
  · rw [Real.rpow_intCast, Real.rpow_intCast, Real.rpow_intCast, mul_zpow]

private theorem half_pow {u p : ℝ} (hu : 0 < u) : u ^ (p + -2⁻¹) = u ^ p * (√u)⁻¹ := by
  rw [Real.rpow_add hu, Real.sqrt_eq_rpow, Real.rpow_neg hu.le]
  norm_num

/-- 5.1.4 #11, recurrence for `(f x)^m (d + e x²)^p (a + b arcsin(c x))` with `c² d + e = 0`, an
integer `p > 0` and odd `m < -1`. -/
theorem rubi514r11_holdsF_real : Rubi.Section5_1_4.rubi514r11.HoldsF .real := by
  have K := PowerCalc.real
  change AntiderivRecHoldsF Interp.real PowerExt.real "x" Rubi.Section5_1_4.rubi514r11.conditions
    Rubi.Section5_1_4.rubi514r11.body Rubi.Section5_1_4.rubi514r11.result
      Rubi.Section5_1_4.rubi514r11.integrals
  intro env hcs t hF
  simp [Rubi.Section5_1_4.rubi514r11, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f,
    env "m" = m, env "p" = p at *
  simp only [K.pow_neg_one, K.pow_two] at *
  simp only [pow_r, def_r, as_r] at *
  obtain ⟨⟨hF0, hQ⟩, hS⟩ := hF
  obtain ⟨he, ⟨pk, hpk⟩, hp, -, hm⟩ := hcs
  have hpi : p = pk := (Interp.real.toInt?_eq _ _).1 hpk
  change 0 < p at hp
  change (m + 1) * 2⁻¹ < 0 at hm
  subst hpi
  obtain rfl : e = -(c ^ 2 * d) := by linarith
  have hI : ∀ᶠ x in 𝓝 t, -1 < c * x ∧ c * x < 1 := hS.eventually_nhds.mono fun x h => mem_of_ev h
  have hI0 := hI.self_of_nhds
  have hm1 : m + 1 ≠ 0 := by linarith
  have hfx0 : f * t ≠ 0 := by
    rcases hF0.self_of_nhds with h | h
    · exact h.ne'
    · exact h.1
  have hf0 : f ≠ 0 := left_ne_zero_of_mul hfx0
  have hFj : ∀ j : ℤ, ∀ᶠ x in 𝓝 t, 0 < f * x ∨ f * x ≠ 0 ∧ ∃ k : ℤ, m + j = ↑k := fun j =>
    hF0.mono fun x h => h.imp_right fun h =>
      ⟨h.1, h.2.elim fun k hk => ⟨k + j, by push_cast; linarith⟩⟩
  have hF1 : ∀ᶠ x in 𝓝 t, 0 < f * x ∨ f * x ≠ 0 ∧ ∃ k : ℤ, m + 1 = ↑k := by
    simpa using hFj 1
  have hF2 : ∀ᶠ x in 𝓝 t, 0 < f * x ∨ f * x ≠ 0 ∧ ∃ k : ℤ, m + 2 = ↑k := by
    simpa using hFj 2
  have hQ0 : d + -(c ^ 2 * d) * t ^ 2 ≠ 0 := by
    rcases hQ.self_of_nhds with h | h
    · exact h.ne'
    · exact h.1
  have hd0 : d ≠ 0 := by
    rintro rfl
    simp at hQ0
  have hQm : ∀ᶠ x in 𝓝 t, 0 < d + -(c ^ 2 * d) * x ^ 2 ∨
      d + -(c ^ 2 * d) * x ^ 2 ≠ 0 ∧ ∃ k : ℤ, (pk : ℝ) + -1 = ↑k :=
    hQ.mono fun x h => h.imp_right fun h => ⟨h.1, ⟨pk - 1, by push_cast; ring⟩⟩
  have hV : ∀ q : ℝ, ∀ᶠ x in 𝓝 t, 0 < 1 + -(c ^ 2 * x ^ 2) ∨
      1 + -(c ^ 2 * x ^ 2) ≠ 0 ∧ ∃ k : ℤ, q = ↑k :=
    fun q => hI.mono fun x hx => Or.inl (by nlinarith [hx.1, hx.2])
  refine ⟨?_, fun Φ i1 i2 => ⟨?_, ?_⟩⟩
  · repeat' apply And.intro
    all_goals first | assumption | exact hV _
  · repeat' apply And.intro
    all_goals first | assumption | (right; exact ⟨hd0, pk, rfl⟩) | (left; simp [hf0, hm1])
  have hV0 : 0 < 1 + -(c ^ 2 * t ^ 2) := by nlinarith [hI0.1, hI0.2]
  have dQ : HasDerivAt (fun x => d + -(c ^ 2 * d) * x ^ 2) (-(c ^ 2 * d) * (2 * t)) t := by
    refine (((hasDerivAt_pow 2 t).const_mul (-(c ^ 2 * d))).const_add d).congr_deriv ?_
    push_cast
    ring
  have dF : HasDerivAt (fun x => f * x) f t := by simpa using (hasDerivAt_id t).const_mul f
  have dFm := dF.rpow_const (p := m + 1) (Or.inl hfx0)
  have dQp := dQ.rpow_const (p := (pk : ℝ)) (Or.inl hQ0)
  have dA := ((arcsin_d hI0).const_mul b).const_add a
  simp only [sub_eq_add_neg, add_neg_cancel_right] at dFm dQp
  have main := ((((dFm.mul dQp).mul dA).const_mul (f * (m + 1))⁻¹).sub
    (i1.const_mul (b * c * d ^ (pk : ℝ) * (f * (m + 1))⁻¹))).sub
      (i2.const_mul (2 * -(c ^ 2 * d) * pk * (f ^ 2 * (m + 1))⁻¹))
  refine (main.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x => ?_)).congr_deriv ?_
  · simp only [Pi.mul_apply, Pi.sub_apply]
    ring
  · have v0 : √(1 + -(c ^ 2 * t ^ 2)) ≠ 0 := Real.sqrt_ne_zero'.2 hV0
    have V0 : (1 + -(c ^ 2 * t ^ 2)) ^ (pk : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hV0 _).ne'
    have D0 : d ^ (pk : ℝ) ≠ 0 := by
      rw [Real.rpow_intCast]
      exact zpow_ne_zero _ hd0
    have eF1 : (f * t) ^ (m + 1) = (f * t) ^ m * (f * t) := Real.rpow_add_one hfx0 m
    have eF2 : (f * t) ^ (m + 2) = (f * t) ^ m * (f * t) * (f * t) := by
      rw [show m + 2 = m + 1 + 1 by ring, Real.rpow_add_one hfx0, eF1]
    have eQ : (d + -(c ^ 2 * d) * t ^ 2) ^ (pk : ℝ) =
        (d + -(c ^ 2 * d) * t ^ 2) ^ ((pk : ℝ) + -1) * (d + -(c ^ 2 * d) * t ^ 2) := by
      rw [← Real.rpow_add_one hQ0]
      ring_nf
    have hdp : d ^ (pk : ℝ) =
        (d + -(c ^ 2 * d) * t ^ 2) ^ (pk : ℝ) * ((1 + -(c ^ 2 * t ^ 2)) ^ (pk : ℝ))⁻¹ := by
      rw [vsplit' hV0 (Or.inr ⟨pk, rfl⟩)]
      field_simp
    simp only [Pi.mul_apply]
    rw [eF2, eF1, half_pow hV0, hdp, eQ]
    generalize (1 + -(c ^ 2 * t ^ 2)) ^ (pk : ℝ) = V at V0 ⊢
    generalize √(1 + -(c ^ 2 * t ^ 2)) = v at v0 ⊢
    field_simp
    ring

/-- 5.1.4 #12, recurrence for `(f x)^m (d + e x²)^p (a + b arccos(c x))` with `c² d + e = 0`, an
integer `p > 0` and odd `m < -1`. -/
theorem rubi514r12_holdsF_real : Rubi.Section5_1_4.rubi514r12.HoldsF .real := by
  have K := PowerCalc.real
  change AntiderivRecHoldsF Interp.real PowerExt.real "x" Rubi.Section5_1_4.rubi514r12.conditions
    Rubi.Section5_1_4.rubi514r12.body Rubi.Section5_1_4.rubi514r12.result
      Rubi.Section5_1_4.rubi514r12.integrals
  intro env hcs t hF
  simp [Rubi.Section5_1_4.rubi514r12, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f,
    env "m" = m, env "p" = p at *
  simp only [K.pow_neg_one, K.pow_two] at *
  simp only [pow_r, def_r, ac_r] at *
  obtain ⟨⟨hF0, hQ⟩, hS⟩ := hF
  obtain ⟨he, ⟨pk, hpk⟩, hp, -, hm⟩ := hcs
  have hpi : p = pk := (Interp.real.toInt?_eq _ _).1 hpk
  change 0 < p at hp
  change (m + 1) * 2⁻¹ < 0 at hm
  subst hpi
  obtain rfl : e = -(c ^ 2 * d) := by linarith
  have hI : ∀ᶠ x in 𝓝 t, -1 < c * x ∧ c * x < 1 := hS.eventually_nhds.mono fun x h => mem_of_ev h
  have hI0 := hI.self_of_nhds
  have hm1 : m + 1 ≠ 0 := by linarith
  have hfx0 : f * t ≠ 0 := by
    rcases hF0.self_of_nhds with h | h
    · exact h.ne'
    · exact h.1
  have hf0 : f ≠ 0 := left_ne_zero_of_mul hfx0
  have hFj : ∀ j : ℤ, ∀ᶠ x in 𝓝 t, 0 < f * x ∨ f * x ≠ 0 ∧ ∃ k : ℤ, m + j = ↑k := fun j =>
    hF0.mono fun x h => h.imp_right fun h =>
      ⟨h.1, h.2.elim fun k hk => ⟨k + j, by push_cast; linarith⟩⟩
  have hF1 : ∀ᶠ x in 𝓝 t, 0 < f * x ∨ f * x ≠ 0 ∧ ∃ k : ℤ, m + 1 = ↑k := by
    simpa using hFj 1
  have hF2 : ∀ᶠ x in 𝓝 t, 0 < f * x ∨ f * x ≠ 0 ∧ ∃ k : ℤ, m + 2 = ↑k := by
    simpa using hFj 2
  have hQ0 : d + -(c ^ 2 * d) * t ^ 2 ≠ 0 := by
    rcases hQ.self_of_nhds with h | h
    · exact h.ne'
    · exact h.1
  have hd0 : d ≠ 0 := by
    rintro rfl
    simp at hQ0
  have hQm : ∀ᶠ x in 𝓝 t, 0 < d + -(c ^ 2 * d) * x ^ 2 ∨
      d + -(c ^ 2 * d) * x ^ 2 ≠ 0 ∧ ∃ k : ℤ, (pk : ℝ) + -1 = ↑k :=
    hQ.mono fun x h => h.imp_right fun h => ⟨h.1, ⟨pk - 1, by push_cast; ring⟩⟩
  have hV : ∀ q : ℝ, ∀ᶠ x in 𝓝 t, 0 < 1 + -(c ^ 2 * x ^ 2) ∨
      1 + -(c ^ 2 * x ^ 2) ≠ 0 ∧ ∃ k : ℤ, q = ↑k :=
    fun q => hI.mono fun x hx => Or.inl (by nlinarith [hx.1, hx.2])
  refine ⟨?_, fun Φ i1 i2 => ⟨?_, ?_⟩⟩
  · repeat' apply And.intro
    all_goals first | assumption | exact hV _
  · repeat' apply And.intro
    all_goals first | assumption | (right; exact ⟨hd0, pk, rfl⟩) | (left; simp [hf0, hm1])
  have hV0 : 0 < 1 + -(c ^ 2 * t ^ 2) := by nlinarith [hI0.1, hI0.2]
  have dQ : HasDerivAt (fun x => d + -(c ^ 2 * d) * x ^ 2) (-(c ^ 2 * d) * (2 * t)) t := by
    refine (((hasDerivAt_pow 2 t).const_mul (-(c ^ 2 * d))).const_add d).congr_deriv ?_
    push_cast
    ring
  have dF : HasDerivAt (fun x => f * x) f t := by simpa using (hasDerivAt_id t).const_mul f
  have dFm := dF.rpow_const (p := m + 1) (Or.inl hfx0)
  have dQp := dQ.rpow_const (p := (pk : ℝ)) (Or.inl hQ0)
  have dA := ((arccos_d hI0).const_mul b).const_add a
  simp only [sub_eq_add_neg, add_neg_cancel_right] at dFm dQp
  have main := ((((dFm.mul dQp).mul dA).const_mul (f * (m + 1))⁻¹).add
    (i1.const_mul (b * c * d ^ (pk : ℝ) * (f * (m + 1))⁻¹))).sub
      (i2.const_mul (2 * -(c ^ 2 * d) * pk * (f ^ 2 * (m + 1))⁻¹))
  refine (main.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x => ?_)).congr_deriv ?_
  · simp only [Pi.mul_apply, Pi.sub_apply, Pi.add_apply]
    ring
  · have v0 : √(1 + -(c ^ 2 * t ^ 2)) ≠ 0 := Real.sqrt_ne_zero'.2 hV0
    have V0 : (1 + -(c ^ 2 * t ^ 2)) ^ (pk : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hV0 _).ne'
    have D0 : d ^ (pk : ℝ) ≠ 0 := by
      rw [Real.rpow_intCast]
      exact zpow_ne_zero _ hd0
    have eF1 : (f * t) ^ (m + 1) = (f * t) ^ m * (f * t) := Real.rpow_add_one hfx0 m
    have eF2 : (f * t) ^ (m + 2) = (f * t) ^ m * (f * t) * (f * t) := by
      rw [show m + 2 = m + 1 + 1 by ring, Real.rpow_add_one hfx0, eF1]
    have eQ : (d + -(c ^ 2 * d) * t ^ 2) ^ (pk : ℝ) =
        (d + -(c ^ 2 * d) * t ^ 2) ^ ((pk : ℝ) + -1) * (d + -(c ^ 2 * d) * t ^ 2) := by
      rw [← Real.rpow_add_one hQ0]
      ring_nf
    have hdp : d ^ (pk : ℝ) =
        (d + -(c ^ 2 * d) * t ^ 2) ^ (pk : ℝ) * ((1 + -(c ^ 2 * t ^ 2)) ^ (pk : ℝ))⁻¹ := by
      rw [vsplit' hV0 (Or.inr ⟨pk, rfl⟩)]
      field_simp
    simp only [Pi.mul_apply]
    rw [eF2, eF1, half_pow hV0, hdp, eQ]
    generalize (1 + -(c ^ 2 * t ^ 2)) ^ (pk : ℝ) = V at V0 ⊢
    generalize √(1 + -(c ^ 2 * t ^ 2)) = v at v0 ⊢
    field_simp
    ring

/-- 5.1.4 #17, recurrence for `(f x)^m (d + e x²)^p (a + b arcsin(c x))^n` with `c² d + e = 0`,
`p > 0` and `m < -1`. -/
theorem rubi514r17_holdsF_real : Rubi.Section5_1_4.rubi514r17.HoldsF .real := by
  have K := PowerCalc.real
  change AntiderivRecHoldsF Interp.real PowerExt.real "x" Rubi.Section5_1_4.rubi514r17.conditions
    Rubi.Section5_1_4.rubi514r17.body Rubi.Section5_1_4.rubi514r17.result
      Rubi.Section5_1_4.rubi514r17.integrals
  intro env hcs t hF
  simp [Rubi.Section5_1_4.rubi514r17, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f,
    env "m" = m, env "n" = n, env "p" = p at *
  simp only [K.pow_neg_one, K.pow_two] at *
  simp only [pow_r, def_r, as_r] at *
  obtain ⟨⟨hF0, hQ⟩, hS, hA⟩ := hF
  obtain ⟨he, hn, hp, hm⟩ := hcs
  change 0 < n at hn
  change 0 < p at hp
  change m < -1 at hm
  obtain rfl : e = -(c ^ 2 * d) := by linarith
  have hI : ∀ᶠ x in 𝓝 t, -1 < c * x ∧ c * x < 1 := hS.eventually_nhds.mono fun x h => mem_of_ev h
  have hI0 := hI.self_of_nhds
  have hV0 : 0 < 1 + -(c ^ 2 * t ^ 2) := by nlinarith [hI0.1, hI0.2]
  have hm1 : m + 1 ≠ 0 := by linarith
  have hfx0 : f * t ≠ 0 := by
    rcases hF0.self_of_nhds with h | h
    · exact h.ne'
    · exact h.1
  have hf0 : f ≠ 0 := left_ne_zero_of_mul hfx0
  have hFj : ∀ j : ℤ, ∀ᶠ x in 𝓝 t, 0 < f * x ∨ f * x ≠ 0 ∧ ∃ k : ℤ, m + j = ↑k := fun j =>
    hF0.mono fun x h => h.imp_right fun h =>
      ⟨h.1, h.2.elim fun k hk => ⟨k + j, by push_cast; linarith⟩⟩
  have hF1 : ∀ᶠ x in 𝓝 t, 0 < f * x ∨ f * x ≠ 0 ∧ ∃ k : ℤ, m + 1 = ↑k := by
    simpa using hFj 1
  have hF2 : ∀ᶠ x in 𝓝 t, 0 < f * x ∨ f * x ≠ 0 ∧ ∃ k : ℤ, m + 2 = ↑k := by
    simpa using hFj 2
  have hQ0 : d + -(c ^ 2 * d) * t ^ 2 ≠ 0 := by
    rcases hQ.self_of_nhds with h | h
    · exact h.ne'
    · exact h.1
  have hd0 : d ≠ 0 := by
    rintro rfl
    simp at hQ0
  have hdk : 0 < d ∨ ∃ k : ℤ, p = k := by
    rcases hQ.self_of_nhds with h | h
    · left
      rw [show d + -(c ^ 2 * d) * t ^ 2 = d * (1 + -(c ^ 2 * t ^ 2)) by ring] at h
      exact pos_of_mul_pos_left h hV0.le
    · exact Or.inr h.2
  have hQm : ∀ᶠ x in 𝓝 t, 0 < d + -(c ^ 2 * d) * x ^ 2 ∨
      d + -(c ^ 2 * d) * x ^ 2 ≠ 0 ∧ ∃ k : ℤ, p + -1 = ↑k :=
    hQ.mono fun x h => h.imp_right fun h =>
      ⟨h.1, h.2.elim fun k hk => ⟨k - 1, by push_cast; linarith⟩⟩
  have hA1 : ∀ᶠ x in 𝓝 t, 0 < a + b * Real.arcsin (c * x) ∨
      a + b * Real.arcsin (c * x) ≠ 0 ∧ ∃ k : ℤ, n + -1 = ↑k :=
    hA.mono fun x h => h.imp_right fun h =>
      ⟨h.1, h.2.elim fun k hk => ⟨k - 1, by push_cast; linarith⟩⟩
  have hV : ∀ q : ℝ, ∀ᶠ x in 𝓝 t, 0 < 1 + -(c ^ 2 * x ^ 2) ∨
      1 + -(c ^ 2 * x ^ 2) ≠ 0 ∧ ∃ k : ℤ, q = ↑k :=
    fun q => hI.mono fun x hx => Or.inl (by nlinarith [hx.1, hx.2])
  have hVp : ∀ᶠ x in 𝓝 t, ¬(1 + -(c ^ 2 * x ^ 2)) ^ p = 0 ∨ 0 < (1 + -(c ^ 2 * x ^ 2)) ^ p ∨
      (1 + -(c ^ 2 * x ^ 2)) ^ p ≠ 0 ∧ ∃ k : ℤ, (-1 : ℝ) = ↑k :=
    hI.mono fun x hx => Or.inl (Real.rpow_pos_of_pos (by nlinarith [hx.1, hx.2]) _).ne'
  refine ⟨?_, fun Φ i1 i2 => ⟨?_, ?_⟩⟩
  · repeat' apply And.intro
    all_goals first | assumption | exact hV _
  · repeat' apply And.intro
    all_goals first | assumption | exact hV _ | (left; simp [hf0, hm1])
  have hA0 : a + b * Real.arcsin (c * t) ≠ 0 := by
    rcases hA.self_of_nhds with h | h
    · exact h.ne'
    · exact h.1
  have dQ : HasDerivAt (fun x => d + -(c ^ 2 * d) * x ^ 2) (-(c ^ 2 * d) * (2 * t)) t := by
    refine (((hasDerivAt_pow 2 t).const_mul (-(c ^ 2 * d))).const_add d).congr_deriv ?_
    push_cast
    ring
  have dF : HasDerivAt (fun x => f * x) f t := by simpa using (hasDerivAt_id t).const_mul f
  have dFm := dF.rpow_const (p := m + 1) (Or.inl hfx0)
  have dQp := dQ.rpow_const (p := p) (Or.inl hQ0)
  have dA := (((arcsin_d hI0).const_mul b).const_add a).rpow_const (p := n) (Or.inl hA0)
  simp only [sub_eq_add_neg, add_neg_cancel_right] at dFm dQp dA
  have main := ((((dFm.mul dQp).mul dA).const_mul (f * (m + 1))⁻¹).sub
    (i1.const_mul (2 * -(c ^ 2 * d) * p * (f ^ 2 * (m + 1))⁻¹))).sub
      (i2.const_mul (b * c * n * (f * (m + 1))⁻¹ * d ^ p))
  refine (main.congr_of_eventuallyEq (hI.mono fun x hx => ?_)).congr_deriv ?_
  · have hVx : 0 < 1 + -(c ^ 2 * x ^ 2) := by nlinarith [hx.1, hx.2]
    have V0 : (1 + -(c ^ 2 * x ^ 2)) ^ p ≠ 0 := (Real.rpow_pos_of_pos hVx _).ne'
    simp only [Pi.mul_apply, Pi.sub_apply]
    rw [vsplit' hVx hdk]
    generalize (1 + -(c ^ 2 * x ^ 2)) ^ p = U at V0 ⊢
    field_simp
    ring
  · have v0 : √(1 + -(c ^ 2 * t ^ 2)) ≠ 0 := Real.sqrt_ne_zero'.2 hV0
    have V0 : (1 + -(c ^ 2 * t ^ 2)) ^ p ≠ 0 := (Real.rpow_pos_of_pos hV0 _).ne'
    have eF1 : (f * t) ^ (m + 1) = (f * t) ^ m * (f * t) := Real.rpow_add_one hfx0 m
    have eF2 : (f * t) ^ (m + 2) = (f * t) ^ m * (f * t) * (f * t) := by
      rw [show m + 2 = m + 1 + 1 by ring, Real.rpow_add_one hfx0, eF1]
    have eQ : (d + -(c ^ 2 * d) * t ^ 2) ^ p =
        (d + -(c ^ 2 * d) * t ^ 2) ^ (p + -1) * (d + -(c ^ 2 * d) * t ^ 2) := by
      rw [← Real.rpow_add_one hQ0]
      ring_nf
    have hdp : d ^ p = (d + -(c ^ 2 * d) * t ^ 2) ^ p * ((1 + -(c ^ 2 * t ^ 2)) ^ p)⁻¹ := by
      rw [vsplit' hV0 hdk]
      field_simp
    simp only [Pi.mul_apply]
    rw [eF2, eF1, half_pow hV0, hdp, eQ]
    generalize (1 + -(c ^ 2 * t ^ 2)) ^ p = V at V0 ⊢
    generalize √(1 + -(c ^ 2 * t ^ 2)) = v at v0 ⊢
    field_simp
    ring

/-- 5.1.4 #18, recurrence for `(f x)^m (d + e x²)^p (a + b arccos(c x))^n` with `c² d + e = 0`,
`p > 0` and `m < -1`. -/
theorem rubi514r18_holdsF_real : Rubi.Section5_1_4.rubi514r18.HoldsF .real := by
  have K := PowerCalc.real
  change AntiderivRecHoldsF Interp.real PowerExt.real "x" Rubi.Section5_1_4.rubi514r18.conditions
    Rubi.Section5_1_4.rubi514r18.body Rubi.Section5_1_4.rubi514r18.result
      Rubi.Section5_1_4.rubi514r18.integrals
  intro env hcs t hF
  simp [Rubi.Section5_1_4.rubi514r18, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f,
    env "m" = m, env "n" = n, env "p" = p at *
  simp only [K.pow_neg_one, K.pow_two] at *
  simp only [pow_r, def_r, ac_r] at *
  obtain ⟨⟨hF0, hQ⟩, hS, hA⟩ := hF
  obtain ⟨he, hn, hp, hm⟩ := hcs
  change 0 < n at hn
  change 0 < p at hp
  change m < -1 at hm
  obtain rfl : e = -(c ^ 2 * d) := by linarith
  have hI : ∀ᶠ x in 𝓝 t, -1 < c * x ∧ c * x < 1 := hS.eventually_nhds.mono fun x h => mem_of_ev h
  have hI0 := hI.self_of_nhds
  have hV0 : 0 < 1 + -(c ^ 2 * t ^ 2) := by nlinarith [hI0.1, hI0.2]
  have hm1 : m + 1 ≠ 0 := by linarith
  have hfx0 : f * t ≠ 0 := by
    rcases hF0.self_of_nhds with h | h
    · exact h.ne'
    · exact h.1
  have hf0 : f ≠ 0 := left_ne_zero_of_mul hfx0
  have hFj : ∀ j : ℤ, ∀ᶠ x in 𝓝 t, 0 < f * x ∨ f * x ≠ 0 ∧ ∃ k : ℤ, m + j = ↑k := fun j =>
    hF0.mono fun x h => h.imp_right fun h =>
      ⟨h.1, h.2.elim fun k hk => ⟨k + j, by push_cast; linarith⟩⟩
  have hF1 : ∀ᶠ x in 𝓝 t, 0 < f * x ∨ f * x ≠ 0 ∧ ∃ k : ℤ, m + 1 = ↑k := by
    simpa using hFj 1
  have hF2 : ∀ᶠ x in 𝓝 t, 0 < f * x ∨ f * x ≠ 0 ∧ ∃ k : ℤ, m + 2 = ↑k := by
    simpa using hFj 2
  have hQ0 : d + -(c ^ 2 * d) * t ^ 2 ≠ 0 := by
    rcases hQ.self_of_nhds with h | h
    · exact h.ne'
    · exact h.1
  have hd0 : d ≠ 0 := by
    rintro rfl
    simp at hQ0
  have hdk : 0 < d ∨ ∃ k : ℤ, p = k := by
    rcases hQ.self_of_nhds with h | h
    · left
      rw [show d + -(c ^ 2 * d) * t ^ 2 = d * (1 + -(c ^ 2 * t ^ 2)) by ring] at h
      exact pos_of_mul_pos_left h hV0.le
    · exact Or.inr h.2
  have hQm : ∀ᶠ x in 𝓝 t, 0 < d + -(c ^ 2 * d) * x ^ 2 ∨
      d + -(c ^ 2 * d) * x ^ 2 ≠ 0 ∧ ∃ k : ℤ, p + -1 = ↑k :=
    hQ.mono fun x h => h.imp_right fun h =>
      ⟨h.1, h.2.elim fun k hk => ⟨k - 1, by push_cast; linarith⟩⟩
  have hA1 : ∀ᶠ x in 𝓝 t, 0 < a + b * Real.arccos (c * x) ∨
      a + b * Real.arccos (c * x) ≠ 0 ∧ ∃ k : ℤ, n + -1 = ↑k :=
    hA.mono fun x h => h.imp_right fun h =>
      ⟨h.1, h.2.elim fun k hk => ⟨k - 1, by push_cast; linarith⟩⟩
  have hV : ∀ q : ℝ, ∀ᶠ x in 𝓝 t, 0 < 1 + -(c ^ 2 * x ^ 2) ∨
      1 + -(c ^ 2 * x ^ 2) ≠ 0 ∧ ∃ k : ℤ, q = ↑k :=
    fun q => hI.mono fun x hx => Or.inl (by nlinarith [hx.1, hx.2])
  have hVp : ∀ᶠ x in 𝓝 t, ¬(1 + -(c ^ 2 * x ^ 2)) ^ p = 0 ∨ 0 < (1 + -(c ^ 2 * x ^ 2)) ^ p ∨
      (1 + -(c ^ 2 * x ^ 2)) ^ p ≠ 0 ∧ ∃ k : ℤ, (-1 : ℝ) = ↑k :=
    hI.mono fun x hx => Or.inl (Real.rpow_pos_of_pos (by nlinarith [hx.1, hx.2]) _).ne'
  refine ⟨?_, fun Φ i1 i2 => ⟨?_, ?_⟩⟩
  · repeat' apply And.intro
    all_goals first | assumption | exact hV _
  · repeat' apply And.intro
    all_goals first | assumption | exact hV _ | (left; simp [hf0, hm1])
  have hA0 : a + b * Real.arccos (c * t) ≠ 0 := by
    rcases hA.self_of_nhds with h | h
    · exact h.ne'
    · exact h.1
  have dQ : HasDerivAt (fun x => d + -(c ^ 2 * d) * x ^ 2) (-(c ^ 2 * d) * (2 * t)) t := by
    refine (((hasDerivAt_pow 2 t).const_mul (-(c ^ 2 * d))).const_add d).congr_deriv ?_
    push_cast
    ring
  have dF : HasDerivAt (fun x => f * x) f t := by simpa using (hasDerivAt_id t).const_mul f
  have dFm := dF.rpow_const (p := m + 1) (Or.inl hfx0)
  have dQp := dQ.rpow_const (p := p) (Or.inl hQ0)
  have dA := (((arccos_d hI0).const_mul b).const_add a).rpow_const (p := n) (Or.inl hA0)
  simp only [sub_eq_add_neg, add_neg_cancel_right] at dFm dQp dA
  have main := ((((dFm.mul dQp).mul dA).const_mul (f * (m + 1))⁻¹).sub
    (i1.const_mul (2 * -(c ^ 2 * d) * p * (f ^ 2 * (m + 1))⁻¹))).sub
      (i2.const_mul (-(b * c * n * (f * (m + 1))⁻¹ * d ^ p)))
  refine (main.congr_of_eventuallyEq (hI.mono fun x hx => ?_)).congr_deriv ?_
  · have hVx : 0 < 1 + -(c ^ 2 * x ^ 2) := by nlinarith [hx.1, hx.2]
    have V0 : (1 + -(c ^ 2 * x ^ 2)) ^ p ≠ 0 := (Real.rpow_pos_of_pos hVx _).ne'
    simp only [Pi.mul_apply, Pi.sub_apply]
    rw [vsplit' hVx hdk]
    generalize (1 + -(c ^ 2 * x ^ 2)) ^ p = U at V0 ⊢
    field_simp
    ring
  · have v0 : √(1 + -(c ^ 2 * t ^ 2)) ≠ 0 := Real.sqrt_ne_zero'.2 hV0
    have V0 : (1 + -(c ^ 2 * t ^ 2)) ^ p ≠ 0 := (Real.rpow_pos_of_pos hV0 _).ne'
    have eF1 : (f * t) ^ (m + 1) = (f * t) ^ m * (f * t) := Real.rpow_add_one hfx0 m
    have eF2 : (f * t) ^ (m + 2) = (f * t) ^ m * (f * t) * (f * t) := by
      rw [show m + 2 = m + 1 + 1 by ring, Real.rpow_add_one hfx0, eF1]
    have eQ : (d + -(c ^ 2 * d) * t ^ 2) ^ p =
        (d + -(c ^ 2 * d) * t ^ 2) ^ (p + -1) * (d + -(c ^ 2 * d) * t ^ 2) := by
      rw [← Real.rpow_add_one hQ0]
      ring_nf
    have hdp : d ^ p = (d + -(c ^ 2 * d) * t ^ 2) ^ p * ((1 + -(c ^ 2 * t ^ 2)) ^ p)⁻¹ := by
      rw [vsplit' hV0 hdk]
      field_simp
    simp only [Pi.mul_apply]
    rw [eF2, eF1, half_pow hV0, hdp, eQ]
    generalize (1 + -(c ^ 2 * t ^ 2)) ^ p = V at V0 ⊢
    generalize √(1 + -(c ^ 2 * t ^ 2)) = v at v0 ⊢
    field_simp
    ring

end OSR.Rubi.Section5_1_4StatedArcsin
