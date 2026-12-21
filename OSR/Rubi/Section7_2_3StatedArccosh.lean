module

public import OSR.FractionalPower.Functions
public import OSR.Rubi.Stated.Section7_2_3

@[expose] public section

/-! # RUBI 7.2.3: `(d + e x²)^p (a + b arcosh (c x))^n`, mechanically stated rules

Proofs over `ℝ` under `fractional_powers/1` of rules stated in `OSR/Rubi/Stated/`. The real `arcosh`
is defined on `[1, ∞)`, so an integrand defined near `x` has `1 < c x` there; with `c² d + e = 0`
(or `e1 = c d1`, `e2 = -c d2`) the powers of `d + e x²` split into a constant times powers of
`1 + c x` and `-1 + c x`, and the ratios in the results are constant. -/

namespace OSR.Rubi.Section7_2_3StatedArccosh

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

private theorem pow_r (u p : ℝ) : PowerExt.real.pow u p = u ^ p := rfl
private theorem def_r (u p : ℝ) :
    PowerExt.real.powDefined u p ↔ 0 < u ∨ u ≠ 0 ∧ ∃ k : ℤ, p = k := Iff.rfl
private theorem atd_r (u : ℝ) : Interp.real.fn .arccosh u = Real.arcosh u := rfl
private theorem lt_r (u : ℝ) : Interp.real.fnDefined .arccosh u ↔ 1 ≤ u := Iff.rfl
private theorem root_r (u : ℝ) : Interp.real.root u 2 = Real.sqrt u := rfl
private theorem rootDef_r (u : ℝ) : Interp.real.rootDefined u 2 ↔ 0 ≤ u := by
  simp [Interp.real, intValue?_eq]

private theorem one_lt_of_ev {c t : ℝ} (h : ∀ᶠ w in 𝓝 t, 1 ≤ c * w) : 1 < c * t := by
  by_contra hn
  have hn := not_lt.1 hn
  have hc : c ≠ 0 := by
    intro h0
    have := h.self_of_nhds
    rw [h0, zero_mul] at this
    linarith
  obtain ⟨ε, hε, hb⟩ := Metric.eventually_nhds_iff.mp h
  rcases lt_or_gt_of_ne hc with hneg | hpos
  · have h1 := hb (y := t + ε / 2) (by
      rw [Real.dist_eq, show t + ε / 2 - t = ε / 2 by ring, abs_of_pos (by linarith)]; linarith)
    nlinarith
  · have h1 := hb (y := t - ε / 2) (by
      rw [Real.dist_eq, show t - ε / 2 - t = -(ε / 2) by ring, abs_neg, abs_of_pos (by linarith)]
      linarith)
    nlinarith

/-- `arcosh (c x)` has derivative `c / (√(1 + c x) √(-1 + c x))` where `1 < c x`. -/
private theorem arcosh_d {c t : ℝ} (h : 1 < c * t) :
    HasDerivAt (fun w => Real.arcosh (c * w))
      (c * (Real.sqrt (1 + c * t) * Real.sqrt (-1 + c * t))⁻¹) t := by
  have hA := (Real.hasDerivAt_arcosh (x := c * t) h).comp t ((hasDerivAt_id' t).const_mul c)
  refine hA.congr_deriv ?_
  rw [show (c * t) ^ 2 - 1 = (1 + c * t) * (-1 + c * t) by ring,
    Real.sqrt_mul (by linarith)]
  ring

/-- `√(1 + c x) √(-1 + c x)` has derivative `c² x / (√(1 + c x) √(-1 + c x))` where `1 < c x`. -/
private theorem s_d {c t : ℝ} (h : 1 < c * t) :
    HasDerivAt (fun w => Real.sqrt (1 + c * w) * Real.sqrt (-1 + c * w))
      (c ^ 2 * t * (Real.sqrt (1 + c * t) * Real.sqrt (-1 + c * t))⁻¹) t := by
  have l1 : HasDerivAt (fun w => 1 + c * w) c t := by
    simpa using ((hasDerivAt_id t).const_mul c).const_add 1
  have l2 : HasDerivAt (fun w => -1 + c * w) c t := by
    simpa using ((hasDerivAt_id t).const_mul c).const_add (-1)
  have u0 : Real.sqrt (1 + c * t) ≠ 0 := Real.sqrt_ne_zero'.2 (by linarith)
  have w0 : Real.sqrt (-1 + c * t) ≠ 0 := Real.sqrt_ne_zero'.2 (by linarith)
  refine ((l1.sqrt (by linarith)).mul (l2.sqrt (by linarith))).congr_deriv ?_
  have hu := Real.sq_sqrt (show (0 : ℝ) ≤ 1 + c * t by linarith)
  have hw := Real.sq_sqrt (show (0 : ℝ) ≤ -1 + c * t by linarith)
  field_simp
  linear_combination c * hu + c * hw

/-- `d + e x²` with `e = -c² d` splits as `(-d) (1 + c x) (-1 + c x)` under a power. -/
private theorem qsplit {d c p x : ℝ} (hx : 1 < c * x) (h : d < 0 ∨ ∃ k : ℤ, p = k) :
    (d + -(c ^ 2 * d) * x ^ 2) ^ p = (-d) ^ p * ((1 + c * x) ^ p * (-1 + c * x) ^ p) := by
  rw [show d + -(c ^ 2 * d) * x ^ 2 = -d * ((1 + c * x) * (-1 + c * x)) by ring]
  rcases h with h | ⟨k, rfl⟩
  · rw [Real.mul_rpow (by linarith) (mul_nonneg (by linarith) (by linarith)),
      Real.mul_rpow (by linarith) (by linarith)]
  · simp only [Real.rpow_intCast, mul_zpow]

private theorem half_pow {u p : ℝ} (hu : 0 < u) : u ^ (p + -2⁻¹) = u ^ p * (√u)⁻¹ := by
  rw [Real.rpow_add hu, Real.sqrt_eq_rpow, Real.rpow_neg hu.le]
  norm_num

private theorem lsplit {d c p x s : ℝ} (hx : 0 < s + c * x) (h : 0 < d ∨ ∃ k : ℤ, p = k) :
    (d * (s + c * x)) ^ p = d ^ p * (s + c * x) ^ p := by
  rcases h with h | ⟨k, rfl⟩
  · rw [Real.mul_rpow h.le hx.le]
  · simp only [Real.rpow_intCast, mul_zpow]

private theorem half_pow' {u p : ℝ} (hu : 0 < u) : u ^ (p + 2⁻¹) = u ^ p * √u := by
  rw [Real.rpow_add hu, Real.sqrt_eq_rpow]
  norm_num

private theorem not_int_three_halves (k : ℤ) : (3 * 2⁻¹ : ℝ) ≠ k := by
  intro h
  have h3 : (3 : ℤ) = 2 * k := by exact_mod_cast (by linarith : (3 : ℝ) = 2 * k)
  omega

/-- A base raised to `3/2` (not an integer) is defined only when it is positive. -/
private theorem pos_of_three_halves {u : ℝ}
    (h : (∃ n, Interp.real.toInt? (3 * 2⁻¹) = some n ∧ (n < 0 → ¬u = 0)) ∨
      0 < u ∨ u ≠ 0 ∧ ∃ k : ℤ, (3 * 2⁻¹ : ℝ) = ↑k) : 0 < u := by
  rcases h with ⟨m, hm, -⟩ | h | ⟨-, k, hk⟩
  · exact absurd ((Interp.real.toInt?_eq _ _).1 hm) (not_int_three_halves m)
  · exact h
  · exact absurd hk (not_int_three_halves k)

/-- 7.2.3 #6, recurrence for `√(d + e x²)` with `c² d + e = 0`, by parts: `√(d + e x²) / (√(1 + c x)
√(-1 + c x))` is the constant `√(-d)`. -/
theorem rubi723r6_holdsF_real : Rubi.Section7_2_3.rubi723r6.HoldsF .real := by
  have K := PowerCalc.real
  change AntiderivRecHoldsF Interp.real PowerExt.real "x" Rubi.Section7_2_3.rubi723r6.conditions
    Rubi.Section7_2_3.rubi723r6.body Rubi.Section7_2_3.rubi723r6.result
      Rubi.Section7_2_3.rubi723r6.integrals
  intro env hcs t hF
  simp [Rubi.Section7_2_3.rubi723r6, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "n" = n at *
  simp only [K.pow_neg_one, K.pow_two] at *
  simp only [pow_r, def_r, atd_r, lt_r, root_r, rootDef_r] at *
  obtain ⟨hR, hC, hA⟩ := hF
  obtain ⟨hce, hn⟩ := hcs
  have ht := one_lt_of_ev hC
  have hC' : ∀ᶠ x in 𝓝 t, 1 < c * x :=
    ((by fun_prop : Continuous fun x : ℝ => c * x).tendsto t).eventually (lt_mem_nhds ht)
  have he : e = -(c ^ 2 * d) := by linarith
  subst he
  have hd : d ≤ 0 := by
    have h0 := hR.self_of_nhds
    by_contra h
    have h := not_le.1 h
    have h1 : 0 < (c * t) ^ 2 - 1 := by nlinarith
    nlinarith [mul_pos h h1]
  have key : ∀ x, 1 < c * x →
      √(d + -(c ^ 2 * d) * x ^ 2) = √(-d) * (√(1 + c * x) * √(-1 + c * x)) := by
    intro x hx
    rw [show d + -(c ^ 2 * d) * x ^ 2 = -d * ((1 + c * x) * (-1 + c * x)) by ring,
      Real.sqrt_mul (by linarith), Real.sqrt_mul (by linarith)]
  have sne : ∀ x, 1 < c * x → √(1 + c * x) * √(-1 + c * x) ≠ 0 := fun x hx =>
    mul_ne_zero (Real.sqrt_ne_zero'.2 (by linarith)) (Real.sqrt_ne_zero'.2 (by linarith))
  have hA1 : ∀ᶠ x in 𝓝 t, 0 < a + b * Real.arcosh (c * x) ∨
      a + b * Real.arcosh (c * x) ≠ 0 ∧ ∃ k : ℤ, n + -1 = ↑k :=
    hA.mono fun x h => h.imp_right fun h =>
      ⟨h.1, h.2.elim fun k hk => ⟨k - 1, by push_cast; linarith⟩⟩
  have r1 : ∀ᶠ x in 𝓝 t, 0 ≤ 1 + c * x := hC'.mono fun x hx => by linarith
  have r2 : ∀ᶠ x in 𝓝 t, 0 ≤ -1 + c * x := hC'.mono fun x hx => by linarith
  have hs : ∀ᶠ x in 𝓝 t, ¬√(1 + c * x) = 0 ∧ ¬√(-1 + c * x) = 0 ∨
      0 < √(1 + c * x) * √(-1 + c * x) ∨ √(1 + c * x) * √(-1 + c * x) ≠ 0 ∧ ∃ k : ℤ, (-1 : ℝ) = k :=
    hC'.mono fun x hx => Or.inl ⟨Real.sqrt_ne_zero'.2 (by linarith),
      Real.sqrt_ne_zero'.2 (by linarith)⟩
  refine ⟨⟨⟨hC, hA1⟩, ⟨hC, hA⟩, ⟨r1, r2⟩, hs⟩, fun Φ i1 i2 =>
    ⟨⟨⟨hR, hC, hA⟩, hR, ⟨r1, r2⟩, hs⟩, ?_⟩⟩
  have hA0 : a + b * Real.arcosh (c * t) ≠ 0 := by
    rcases hA.self_of_nhds with h | h
    · exact h.ne'
    · exact h.1
  have dA := ((arcosh_d ht).const_mul b).const_add a
  have dP := dA.rpow_const (p := n) (Or.inl hA0)
  simp only [sub_eq_add_neg] at dP
  have main := ((((hasDerivAt_id t).mul (s_d ht)).mul dP).const_mul (√(-d) * 2⁻¹)).sub
    ((i1.const_mul (b * c * n * 2⁻¹ * √(-d))).add (i2.const_mul (2⁻¹ * √(-d))))
  refine (main.congr_of_eventuallyEq ?_).congr_deriv ?_
  · filter_upwards [hC'] with x hx
    have u0 : √(1 + c * x) ≠ 0 := Real.sqrt_ne_zero'.2 (by linarith)
    have w0 : √(-1 + c * x) ≠ 0 := Real.sqrt_ne_zero'.2 (by linarith)
    simp only [key x hx, Pi.mul_apply, Pi.add_apply, Pi.sub_apply, id]
    generalize √(1 + c * x) = u at u0 ⊢
    generalize √(-1 + c * x) = w at w0 ⊢
    field_simp
    ring
  · rw [key t ht]
    have u0 : √(1 + c * t) ≠ 0 := Real.sqrt_ne_zero'.2 (by linarith)
    have w0 : √(-1 + c * t) ≠ 0 := Real.sqrt_ne_zero'.2 (by linarith)
    have hu := Real.sq_sqrt (show (0 : ℝ) ≤ 1 + c * t by linarith)
    have hw := Real.sq_sqrt (show (0 : ℝ) ≤ -1 + c * t by linarith)
    simp only [Pi.mul_apply, id]
    field_simp
    linear_combination (-(√(-d) * (a + b * Real.arcosh (c * t)) ^ n * √(-1 + c * t) ^ 2)) * hu +
      (-(√(-d) * (a + b * Real.arcosh (c * t)) ^ n * (1 + c * t))) * hw

/-- 7.2.3 #7, recurrence for `√(d1 + e1 x) √(d2 + e2 x)` with `e1 = c d1`, `e2 = -c d2`: the ratio
of square roots is the constant `√d1 √(-d2)`. -/
theorem rubi723r7_holdsF_real : Rubi.Section7_2_3.rubi723r7.HoldsF .real := by
  have K := PowerCalc.real
  change AntiderivRecHoldsF Interp.real PowerExt.real "x" Rubi.Section7_2_3.rubi723r7.conditions
    Rubi.Section7_2_3.rubi723r7.body Rubi.Section7_2_3.rubi723r7.result
      Rubi.Section7_2_3.rubi723r7.integrals
  intro env hcs t hF
  simp [Rubi.Section7_2_3.rubi723r7, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d1" = d1, env "d2" = d2,
    env "e1" = e1, env "e2" = e2, env "n" = n at *
  simp only [K.pow_neg_one] at *
  simp only [pow_r, def_r, atd_r, lt_r, root_r, rootDef_r] at *
  obtain ⟨⟨hR1, hR2⟩, hC, hA⟩ := hF
  obtain ⟨he1, he2, hn⟩ := hcs
  subst he1 he2
  have ht := one_lt_of_ev hC
  have hC' : ∀ᶠ x in 𝓝 t, 1 < c * x :=
    ((by fun_prop : Continuous fun x : ℝ => c * x).tendsto t).eventually (lt_mem_nhds ht)
  have hd1 : 0 ≤ d1 := by
    have h0 := hR1.self_of_nhds
    by_contra h
    have h := not_le.1 h
    nlinarith
  have hd2 : d2 ≤ 0 := by
    have h0 := hR2.self_of_nhds
    by_contra h
    have h := not_le.1 h
    nlinarith
  have key1 : ∀ x, 1 < c * x → √(d1 + c * d1 * x) = √d1 * √(1 + c * x) := by
    intro x hx
    rw [show d1 + c * d1 * x = d1 * (1 + c * x) by ring, Real.sqrt_mul hd1]
  have key2 : ∀ x, 1 < c * x → √(d2 + -(c * d2) * x) = √(-d2) * √(-1 + c * x) := by
    intro x hx
    rw [show d2 + -(c * d2) * x = -d2 * (-1 + c * x) by ring, Real.sqrt_mul (by linarith)]
  have sne : ∀ x, 1 < c * x → √(1 + c * x) * √(-1 + c * x) ≠ 0 := fun x hx =>
    mul_ne_zero (Real.sqrt_ne_zero'.2 (by linarith)) (Real.sqrt_ne_zero'.2 (by linarith))
  have hA1 : ∀ᶠ x in 𝓝 t, 0 < a + b * Real.arcosh (c * x) ∨
      a + b * Real.arcosh (c * x) ≠ 0 ∧ ∃ k : ℤ, n + -1 = ↑k :=
    hA.mono fun x h => h.imp_right fun h =>
      ⟨h.1, h.2.elim fun k hk => ⟨k - 1, by push_cast; linarith⟩⟩
  have r1 : ∀ᶠ x in 𝓝 t, 0 ≤ 1 + c * x := hC'.mono fun x hx => by linarith
  have r2 : ∀ᶠ x in 𝓝 t, 0 ≤ -1 + c * x := hC'.mono fun x hx => by linarith
  have hs : ∀ᶠ x in 𝓝 t, ¬√(1 + c * x) = 0 ∧ ¬√(-1 + c * x) = 0 ∨
      0 < √(1 + c * x) * √(-1 + c * x) ∨ √(1 + c * x) * √(-1 + c * x) ≠ 0 ∧ ∃ k : ℤ, (-1 : ℝ) = k :=
    hC'.mono fun x hx => Or.inl ⟨Real.sqrt_ne_zero'.2 (by linarith),
      Real.sqrt_ne_zero'.2 (by linarith)⟩
  have hs1 : ∀ᶠ x in 𝓝 t, ¬√(1 + c * x) = 0 ∨ 0 < √(1 + c * x) ∨
      √(1 + c * x) ≠ 0 ∧ ∃ k : ℤ, (-1 : ℝ) = k :=
    hC'.mono fun x hx => Or.inl (Real.sqrt_ne_zero'.2 (by linarith))
  have hs2 : ∀ᶠ x in 𝓝 t, ¬√(-1 + c * x) = 0 ∨ 0 < √(-1 + c * x) ∨
      √(-1 + c * x) ≠ 0 ∧ ∃ k : ℤ, (-1 : ℝ) = k :=
    hC'.mono fun x hx => Or.inl (Real.sqrt_ne_zero'.2 (by linarith))
  refine ⟨?_, fun Φ i1 i2 => ⟨?_, ?_⟩⟩
  · repeat' apply And.intro
    all_goals assumption
  · repeat' apply And.intro
    all_goals assumption
  have hA0 : a + b * Real.arcosh (c * t) ≠ 0 := by
    rcases hA.self_of_nhds with h | h
    · exact h.ne'
    · exact h.1
  have dA := ((arcosh_d ht).const_mul b).const_add a
  have dP := dA.rpow_const (p := n) (Or.inl hA0)
  simp only [sub_eq_add_neg] at dP
  have main := ((((hasDerivAt_id t).mul (s_d ht)).mul dP).const_mul (√d1 * √(-d2) * 2⁻¹)).sub
    ((i1.const_mul (b * c * n * 2⁻¹ * (√d1 * √(-d2)))).add (i2.const_mul (2⁻¹ * (√d1 * √(-d2)))))
  refine (main.congr_of_eventuallyEq ?_).congr_deriv ?_
  · filter_upwards [hC'] with x hx
    have u0 : √(1 + c * x) ≠ 0 := Real.sqrt_ne_zero'.2 (by linarith)
    have w0 : √(-1 + c * x) ≠ 0 := Real.sqrt_ne_zero'.2 (by linarith)
    simp only [key1 x hx, key2 x hx, Pi.mul_apply, Pi.add_apply, Pi.sub_apply, id]
    generalize √(1 + c * x) = u at u0 ⊢
    generalize √(-1 + c * x) = w at w0 ⊢
    field_simp
    ring
  · rw [key1 t ht, key2 t ht]
    have u0 : √(1 + c * t) ≠ 0 := Real.sqrt_ne_zero'.2 (by linarith)
    have w0 : √(-1 + c * t) ≠ 0 := Real.sqrt_ne_zero'.2 (by linarith)
    have hu := Real.sq_sqrt (show (0 : ℝ) ≤ 1 + c * t by linarith)
    have hw := Real.sq_sqrt (show (0 : ℝ) ≤ -1 + c * t by linarith)
    simp only [Pi.mul_apply, id]
    field_simp
    linear_combination (-(√d1 * √(-d2) * (a + b * Real.arcosh (c * t)) ^ n * √(-1 + c *
      t) ^ 2)) * hu +
      (-(√d1 * √(-d2) * (a + b * Real.arcosh (c * t)) ^ n * (1 + c * t))) * hw

/-- 7.2.3 #8, recurrence for `(d + e x²)^p` with `p > 0`: `(d + e x²)^p = (-d)^p (1 + c x)^p (-1 + c
x)^p`. -/
theorem rubi723r8_holdsF_real : Rubi.Section7_2_3.rubi723r8.HoldsF .real := by
  have K := PowerCalc.real
  change AntiderivRecHoldsF Interp.real PowerExt.real "x" Rubi.Section7_2_3.rubi723r8.conditions
    Rubi.Section7_2_3.rubi723r8.body Rubi.Section7_2_3.rubi723r8.result
      Rubi.Section7_2_3.rubi723r8.integrals
  intro env hcs t hF
  simp [Rubi.Section7_2_3.rubi723r8, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "n" = n,
    env "p" = p at *
  simp only [K.pow_neg_one, K.pow_two] at *
  simp only [pow_r, def_r, atd_r, lt_r] at *
  obtain ⟨hQ, hC, hA⟩ := hF
  obtain ⟨hce, hn, hp⟩ := hcs
  change 0 < n at hn
  change 0 < p at hp
  have ht := one_lt_of_ev hC
  have hC' : ∀ᶠ x in 𝓝 t, 1 < c * x :=
    ((by fun_prop : Continuous fun x : ℝ => c * x).tendsto t).eventually (lt_mem_nhds ht)
  have he : e = -(c ^ 2 * d) := by linarith
  subst he
  have hdk : d < 0 ∨ ∃ k : ℤ, p = k := by
    rcases hQ.self_of_nhds with h | h
    · left
      by_contra h'
      have h' := not_lt.1 h'
      nlinarith [mul_nonneg h' (show (0 : ℝ) ≤ (c * t) ^ 2 - 1 by nlinarith)]
    · exact Or.inr h.2
  have hQ0 : d + -(c ^ 2 * d) * t ^ 2 ≠ 0 := by
    rcases hQ.self_of_nhds with h | h
    · exact h.ne'
    · exact h.1
  have hd0 : d ≠ 0 := by
    rintro rfl
    simp at hQ0
  have hK : (-d) ^ p ≠ 0 := by
    rcases hdk with h | ⟨k, rfl⟩
    · exact (Real.rpow_pos_of_pos (by linarith) _).ne'
    · rw [Real.rpow_intCast]
      exact zpow_ne_zero _ (neg_ne_zero.2 hd0)
  have hA1 : ∀ᶠ x in 𝓝 t, 0 < a + b * Real.arcosh (c * x) ∨
      a + b * Real.arcosh (c * x) ≠ 0 ∧ ∃ k : ℤ, n + -1 = ↑k :=
    hA.mono fun x h => h.imp_right fun h =>
      ⟨h.1, h.2.elim fun k hk => ⟨k - 1, by push_cast; linarith⟩⟩
  have hQ1 : ∀ᶠ x in 𝓝 t, 0 < d + -(c ^ 2 * d) * x ^ 2 ∨
      d + -(c ^ 2 * d) * x ^ 2 ≠ 0 ∧ ∃ k : ℤ, p + -1 = ↑k :=
    hQ.mono fun x h => h.imp_right fun h =>
      ⟨h.1, h.2.elim fun k hk => ⟨k - 1, by push_cast; linarith⟩⟩
  have hUq : ∀ q : ℝ, ∀ᶠ x in 𝓝 t, 0 < 1 + c * x ∨ 1 + c * x ≠ 0 ∧ ∃ k : ℤ, q = ↑k :=
    fun q => hC'.mono fun x hx => Or.inl (by linarith)
  have hWq : ∀ q : ℝ, ∀ᶠ x in 𝓝 t, 0 < -1 + c * x ∨ -1 + c * x ≠ 0 ∧ ∃ k : ℤ, q = ↑k :=
    fun q => hC'.mono fun x hx => Or.inl (by linarith)
  have hUW : ∀ᶠ x in 𝓝 t, ¬(1 + c * x) ^ p = 0 ∧ ¬(-1 + c * x) ^ p = 0 ∨
      0 < (1 + c * x) ^ p * (-1 + c * x) ^ p ∨
        (1 + c * x) ^ p * (-1 + c * x) ^ p ≠ 0 ∧ ∃ k : ℤ, (-1 : ℝ) = ↑k :=
    hC'.mono fun x hx => Or.inl ⟨(Real.rpow_pos_of_pos (by linarith) p).ne',
      (Real.rpow_pos_of_pos (by linarith) p).ne'⟩
  have h2p : ¬2 * p + 1 = 0 ∨ 0 < 2 * p + 1 ∨ 2 * p + 1 ≠ 0 ∧ ∃ k : ℤ, (-1 : ℝ) = ↑k :=
    Or.inl (by linarith)
  refine ⟨?_, fun Φ i1 i2 => ⟨?_, ?_⟩⟩
  · repeat' apply And.intro
    all_goals first | assumption | exact hUq _ | exact hWq _
  · repeat' apply And.intro
    all_goals first | assumption | exact hUq _ | exact hWq _
  have hU0 : 0 < 1 + c * t := by linarith
  have hW0 : 0 < -1 + c * t := by linarith
  have hA0 : a + b * Real.arcosh (c * t) ≠ 0 := by
    rcases hA.self_of_nhds with h | h
    · exact h.ne'
    · exact h.1
  have dQ : HasDerivAt (fun x => d + -(c ^ 2 * d) * x ^ 2) (-(c ^ 2 * d) * (2 * t)) t := by
    refine (((hasDerivAt_pow 2 t).const_mul (-(c ^ 2 * d))).const_add d).congr_deriv ?_
    push_cast
    ring
  have dQp := dQ.rpow_const (p := p) (Or.inl hQ0)
  have dP := (((arcosh_d ht).const_mul b).const_add a).rpow_const (p := n) (Or.inl hA0)
  simp only [sub_eq_add_neg] at dQp dP
  have main := (((((hasDerivAt_id t).mul dQp).mul dP).const_mul (2 * p + 1)⁻¹).add
    (i1.const_mul (2 * d * p * (2 * p + 1)⁻¹))).sub
      (i2.const_mul (b * c * n * (2 * p + 1)⁻¹ * (-d) ^ p))
  have h2p0 : 2 * p + 1 ≠ 0 := by linarith
  refine (main.congr_of_eventuallyEq ?_).congr_deriv ?_
  · filter_upwards [hC'] with x hx
    have u0 : (1 + c * x) ^ p ≠ 0 := (Real.rpow_pos_of_pos (by linarith) p).ne'
    have w0 : (-1 + c * x) ^ p ≠ 0 := (Real.rpow_pos_of_pos (by linarith) p).ne'
    simp only [Pi.mul_apply, Pi.add_apply, Pi.sub_apply, id]
    rw [qsplit hx hdk]
    generalize (1 + c * x) ^ p = u at u0 ⊢
    generalize (-1 + c * x) ^ p = w at w0 ⊢
    field_simp
    ring
  · have eQ : (d + -(c ^ 2 * d) * t ^ 2) ^ (p + -1) =
        (d + -(c ^ 2 * d) * t ^ 2) ^ p / (d + -(c ^ 2 * d) * t ^ 2) := by
      rw [← sub_eq_add_neg, Real.rpow_sub_one hQ0]
    have u0 : √(1 + c * t) ≠ 0 := Real.sqrt_ne_zero'.2 hU0
    have w0 : √(-1 + c * t) ≠ 0 := Real.sqrt_ne_zero'.2 hW0
    have hu := Real.sq_sqrt hU0.le
    have hw := Real.sq_sqrt hW0.le
    have U0 : (1 + c * t) ^ p ≠ 0 := (Real.rpow_pos_of_pos hU0 p).ne'
    have W0 : (-1 + c * t) ^ p ≠ 0 := (Real.rpow_pos_of_pos hW0 p).ne'
    simp only [Pi.mul_apply, id]
    have hq : 1 - c ^ 2 * t ^ 2 ≠ 0 := (show 1 - c ^ 2 * t ^ 2 < 0 by nlinarith).ne
    rw [eQ, half_pow hU0, half_pow hW0, qsplit ht hdk]
    field_simp
    linear_combination (2 * p * ((a + b * Real.arcosh (c * t)) ^ n * √(1 + c * t) *
      √(-1 + c * t))) * inv_mul_cancel₀ hq

/-- 7.2.3 #9, recurrence for `(d1 + e1 x)^p (d2 + e2 x)^p` with `p > 0`: each factor splits off
`d1^p` and `(-d2)^p`. -/
theorem rubi723r9_holdsF_real : Rubi.Section7_2_3.rubi723r9.HoldsF .real := by
  have K := PowerCalc.real
  change AntiderivRecHoldsF Interp.real PowerExt.real "x" Rubi.Section7_2_3.rubi723r9.conditions
    Rubi.Section7_2_3.rubi723r9.body Rubi.Section7_2_3.rubi723r9.result
      Rubi.Section7_2_3.rubi723r9.integrals
  intro env hcs t hF
  simp [Rubi.Section7_2_3.rubi723r9, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d1" = d1, env "d2" = d2, env "e1" = e1,
    env "e2" = e2, env "n" = n, env "p" = p at *
  simp only [K.pow_neg_one] at *
  simp only [pow_r, def_r, atd_r, lt_r] at *
  obtain ⟨⟨hQ1, hQ2⟩, hC, hA⟩ := hF
  obtain ⟨he1, he2, hn, hp⟩ := hcs
  change 0 < n at hn
  change 0 < p at hp
  subst he1 he2
  have ht := one_lt_of_ev hC
  have hC' : ∀ᶠ x in 𝓝 t, 1 < c * x :=
    ((by fun_prop : Continuous fun x : ℝ => c * x).tendsto t).eventually (lt_mem_nhds ht)
  have f1 : ∀ x, d1 + c * d1 * x = d1 * (1 + c * x) := fun x => by ring
  have f2 : ∀ x, d2 + -(c * d2) * x = -d2 * (-1 + c * x) := fun x => by ring
  have k1 : 0 < d1 ∨ ∃ k : ℤ, p = k := by
    rcases hQ1.self_of_nhds with h | h
    · left
      rw [f1] at h
      exact pos_of_mul_pos_left h (by linarith)
    · exact Or.inr h.2
  have k2 : 0 < -d2 ∨ ∃ k : ℤ, p = k := by
    rcases hQ2.self_of_nhds with h | h
    · left
      rw [f2] at h
      exact pos_of_mul_pos_left h (by linarith)
    · exact Or.inr h.2
  have q1 : d1 + c * d1 * t ≠ 0 := by
    rcases hQ1.self_of_nhds with h | h
    · exact h.ne'
    · exact h.1
  have q2 : d2 + -(c * d2) * t ≠ 0 := by
    rcases hQ2.self_of_nhds with h | h
    · exact h.ne'
    · exact h.1
  have l1 : ∀ x, 1 < c * x → (d1 + c * d1 * x) ^ p = d1 ^ p * (1 + c * x) ^ p := fun x hx => by
    rw [f1, lsplit (by linarith) k1]
  have l2 : ∀ x, 1 < c * x → (d2 + -(c * d2) * x) ^ p = (-d2) ^ p * (-1 + c * x) ^ p :=
    fun x hx => by rw [f2, lsplit (by linarith) k2]
  have hA1 : ∀ᶠ x in 𝓝 t, 0 < a + b * Real.arcosh (c * x) ∨
      a + b * Real.arcosh (c * x) ≠ 0 ∧ ∃ k : ℤ, n + -1 = ↑k :=
    hA.mono fun x h => h.imp_right fun h =>
      ⟨h.1, h.2.elim fun k hk => ⟨k - 1, by push_cast; linarith⟩⟩
  have hQ1' : ∀ᶠ x in 𝓝 t, 0 < d1 + c * d1 * x ∨ d1 + c * d1 * x ≠ 0 ∧ ∃ k : ℤ, p + -1 = ↑k :=
    hQ1.mono fun x h => h.imp_right fun h =>
      ⟨h.1, h.2.elim fun k hk => ⟨k - 1, by push_cast; linarith⟩⟩
  have hQ2' : ∀ᶠ x in 𝓝 t, 0 < d2 + -(c * d2) * x ∨
      d2 + -(c * d2) * x ≠ 0 ∧ ∃ k : ℤ, p + -1 = ↑k :=
    hQ2.mono fun x h => h.imp_right fun h =>
      ⟨h.1, h.2.elim fun k hk => ⟨k - 1, by push_cast; linarith⟩⟩
  have hUq : ∀ q : ℝ, ∀ᶠ x in 𝓝 t, 0 < 1 + c * x ∨ 1 + c * x ≠ 0 ∧ ∃ k : ℤ, q = ↑k :=
    fun q => hC'.mono fun x hx => Or.inl (by linarith)
  have hWq : ∀ q : ℝ, ∀ᶠ x in 𝓝 t, 0 < -1 + c * x ∨ -1 + c * x ≠ 0 ∧ ∃ k : ℤ, q = ↑k :=
    fun q => hC'.mono fun x hx => Or.inl (by linarith)
  have hU1 : ∀ᶠ x in 𝓝 t, ¬(1 + c * x) ^ p = 0 ∨ 0 < (1 + c * x) ^ p ∨
      (1 + c * x) ^ p ≠ 0 ∧ ∃ k : ℤ, (-1 : ℝ) = ↑k :=
    hC'.mono fun x hx => Or.inl (Real.rpow_pos_of_pos (by linarith) p).ne'
  have hW1 : ∀ᶠ x in 𝓝 t, ¬(-1 + c * x) ^ p = 0 ∨ 0 < (-1 + c * x) ^ p ∨
      (-1 + c * x) ^ p ≠ 0 ∧ ∃ k : ℤ, (-1 : ℝ) = ↑k :=
    hC'.mono fun x hx => Or.inl (Real.rpow_pos_of_pos (by linarith) p).ne'
  have h2p : ¬2 * p + 1 = 0 ∨ 0 < 2 * p + 1 ∨ 2 * p + 1 ≠ 0 ∧ ∃ k : ℤ, (-1 : ℝ) = ↑k :=
    Or.inl (by linarith)
  refine ⟨?_, fun Φ i1 i2 => ⟨?_, ?_⟩⟩
  · repeat' apply And.intro
    all_goals first | assumption | exact hUq _ | exact hWq _
  · repeat' apply And.intro
    all_goals first | assumption | exact hUq _ | exact hWq _
  have hU0 : 0 < 1 + c * t := by linarith
  have hW0 : 0 < -1 + c * t := by linarith
  have hA0 : a + b * Real.arcosh (c * t) ≠ 0 := by
    rcases hA.self_of_nhds with h | h
    · exact h.ne'
    · exact h.1
  have dQ1 : HasDerivAt (fun x => d1 + c * d1 * x) (c * d1) t := by
    simpa using ((hasDerivAt_id t).const_mul (c * d1)).const_add d1
  have dQ2 : HasDerivAt (fun x => d2 + -(c * d2) * x) (-(c * d2)) t := by
    simpa using ((hasDerivAt_id t).const_mul (-(c * d2))).const_add d2
  have dP1 := dQ1.rpow_const (p := p) (Or.inl q1)
  have dP2 := dQ2.rpow_const (p := p) (Or.inl q2)
  have dP := (((arcosh_d ht).const_mul b).const_add a).rpow_const (p := n) (Or.inl hA0)
  simp only [sub_eq_add_neg] at dP1 dP2 dP
  have main := ((((((hasDerivAt_id t).mul dP1).mul dP2).mul dP).const_mul (2 * p + 1)⁻¹).add
    (i1.const_mul (2 * d1 * d2 * p * (2 * p + 1)⁻¹))).sub
      (i2.const_mul (b * c * n * (2 * p + 1)⁻¹ * (d1 ^ p * (-d2) ^ p)))
  have h2p0 : 2 * p + 1 ≠ 0 := by linarith
  refine (main.congr_of_eventuallyEq ?_).congr_deriv ?_
  · filter_upwards [hC'] with x hx
    have u0 : (1 + c * x) ^ p ≠ 0 := (Real.rpow_pos_of_pos (by linarith) p).ne'
    have w0 : (-1 + c * x) ^ p ≠ 0 := (Real.rpow_pos_of_pos (by linarith) p).ne'
    simp only [Pi.mul_apply, Pi.add_apply, Pi.sub_apply, id]
    rw [l1 x hx, l2 x hx]
    generalize (1 + c * x) ^ p = u at u0 ⊢
    generalize (-1 + c * x) ^ p = w at w0 ⊢
    field_simp
    ring
  · have hd1 : d1 ≠ 0 := by
      rintro rfl
      simp at q1
    have hd2 : -d2 ≠ 0 := by
      intro h
      rw [neg_eq_zero] at h
      subst h
      simp at q2
    have e1 : (d1 + c * d1 * t) ^ (p + -1) = d1 ^ p * (1 + c * t) ^ p / (d1 * (1 + c * t)) := by
      rw [← sub_eq_add_neg, Real.rpow_sub_one q1, l1 t ht, f1]
    have e2 : (d2 + -(c * d2) * t) ^ (p + -1) =
        (-d2) ^ p * (-1 + c * t) ^ p / (-d2 * (-1 + c * t)) := by
      rw [← sub_eq_add_neg, Real.rpow_sub_one q2, l2 t ht, f2]
    have u0 : √(1 + c * t) ≠ 0 := Real.sqrt_ne_zero'.2 hU0
    have w0 : √(-1 + c * t) ≠ 0 := Real.sqrt_ne_zero'.2 hW0
    have U0 : (1 + c * t) ^ p ≠ 0 := (Real.rpow_pos_of_pos hU0 p).ne'
    have W0 : (-1 + c * t) ^ p ≠ 0 := (Real.rpow_pos_of_pos hW0 p).ne'
    have U1 : 1 + c * t ≠ 0 := hU0.ne'
    have W1 : -1 + c * t ≠ 0 := hW0.ne'
    simp only [Pi.mul_apply, id]
    have hd2' : d2 ≠ 0 := fun h => hd2 (by rw [h, neg_zero])
    rw [e1, e2, half_pow hU0, half_pow hW0, l1 t ht, l2 t ht]
    field_simp
    ring

/-- 7.2.3 #12, recurrence for `(d + e x²)^p` with `p < -1`, `p ≠ -3/2`: the same splitting as #8. -/
theorem rubi723r12_holdsF_real : Rubi.Section7_2_3.rubi723r12.HoldsF .real := by
  have K := PowerCalc.real
  change AntiderivRecHoldsF Interp.real PowerExt.real "x" Rubi.Section7_2_3.rubi723r12.conditions
    Rubi.Section7_2_3.rubi723r12.body Rubi.Section7_2_3.rubi723r12.result
      Rubi.Section7_2_3.rubi723r12.integrals
  intro env hcs t hF
  simp [Rubi.Section7_2_3.rubi723r12, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "n" = n,
    env "p" = p at *
  simp only [K.pow_neg_one, K.pow_two] at *
  simp only [pow_r, def_r, atd_r, lt_r] at *
  obtain ⟨hQ, hC, hA⟩ := hF
  obtain ⟨hce, hn, hp, hp3⟩ := hcs
  change 0 < n at hn
  change p < -1 at hp
  have ht := one_lt_of_ev hC
  have hC' : ∀ᶠ x in 𝓝 t, 1 < c * x :=
    ((by fun_prop : Continuous fun x : ℝ => c * x).tendsto t).eventually (lt_mem_nhds ht)
  have he : e = -(c ^ 2 * d) := by linarith
  subst he
  have hdk : d < 0 ∨ ∃ k : ℤ, p = k := by
    rcases hQ.self_of_nhds with h | h
    · left
      by_contra h'
      have h' := not_lt.1 h'
      nlinarith [mul_nonneg h' (show (0 : ℝ) ≤ (c * t) ^ 2 - 1 by nlinarith)]
    · exact Or.inr h.2
  have hQ0 : d + -(c ^ 2 * d) * t ^ 2 ≠ 0 := by
    rcases hQ.self_of_nhds with h | h
    · exact h.ne'
    · exact h.1
  have hd0 : d ≠ 0 := by
    rintro rfl
    simp at hQ0
  have hK : (-d) ^ p ≠ 0 := by
    rcases hdk with h | ⟨k, rfl⟩
    · exact (Real.rpow_pos_of_pos (by linarith) _).ne'
    · rw [Real.rpow_intCast]
      exact zpow_ne_zero _ (neg_ne_zero.2 hd0)
  have hA1 : ∀ᶠ x in 𝓝 t, 0 < a + b * Real.arcosh (c * x) ∨
      a + b * Real.arcosh (c * x) ≠ 0 ∧ ∃ k : ℤ, n + -1 = ↑k :=
    hA.mono fun x h => h.imp_right fun h =>
      ⟨h.1, h.2.elim fun k hk => ⟨k - 1, by push_cast; linarith⟩⟩
  have hQ1 : ∀ᶠ x in 𝓝 t, 0 < d + -(c ^ 2 * d) * x ^ 2 ∨
      d + -(c ^ 2 * d) * x ^ 2 ≠ 0 ∧ ∃ k : ℤ, p + 1 = ↑k :=
    hQ.mono fun x h => h.imp_right fun h =>
      ⟨h.1, h.2.elim fun k hk => ⟨k + 1, by push_cast; linarith⟩⟩
  have hp1 : p + 1 ≠ 0 := by linarith
  have hUq : ∀ q : ℝ, ∀ᶠ x in 𝓝 t, 0 < 1 + c * x ∨ 1 + c * x ≠ 0 ∧ ∃ k : ℤ, q = ↑k :=
    fun q => hC'.mono fun x hx => Or.inl (by linarith)
  have hWq : ∀ q : ℝ, ∀ᶠ x in 𝓝 t, 0 < -1 + c * x ∨ -1 + c * x ≠ 0 ∧ ∃ k : ℤ, q = ↑k :=
    fun q => hC'.mono fun x hx => Or.inl (by linarith)
  have hUW : ∀ᶠ x in 𝓝 t, ¬(1 + c * x) ^ p = 0 ∧ ¬(-1 + c * x) ^ p = 0 ∨
      0 < (1 + c * x) ^ p * (-1 + c * x) ^ p ∨
        (1 + c * x) ^ p * (-1 + c * x) ^ p ≠ 0 ∧ ∃ k : ℤ, (-1 : ℝ) = ↑k :=
    hC'.mono fun x hx => Or.inl ⟨(Real.rpow_pos_of_pos (by linarith) p).ne',
      (Real.rpow_pos_of_pos (by linarith) p).ne'⟩
  refine ⟨?_, fun Φ i1 i2 => ⟨?_, ?_⟩⟩
  · repeat' apply And.intro
    all_goals first | assumption | exact hUq _ | exact hWq _
  · repeat' apply And.intro
    all_goals first | assumption | exact hUq _ | exact hWq _ | (left; simp [hd0, hp1])
  have hU0 : 0 < 1 + c * t := by linarith
  have hW0 : 0 < -1 + c * t := by linarith
  have hA0 : a + b * Real.arcosh (c * t) ≠ 0 := by
    rcases hA.self_of_nhds with h | h
    · exact h.ne'
    · exact h.1
  have dQ : HasDerivAt (fun x => d + -(c ^ 2 * d) * x ^ 2) (-(c ^ 2 * d) * (2 * t)) t := by
    refine (((hasDerivAt_pow 2 t).const_mul (-(c ^ 2 * d))).const_add d).congr_deriv ?_
    push_cast
    ring
  have dQp := dQ.rpow_const (p := p + 1) (Or.inl hQ0)
  have dP := (((arcosh_d ht).const_mul b).const_add a).rpow_const (p := n) (Or.inl hA0)
  simp only [sub_eq_add_neg, add_neg_cancel_right] at dQp dP
  have main := (((((hasDerivAt_id t).mul dQp).mul dP).const_mul (-(2 * d * (p + 1))⁻¹)).add
    (i1.const_mul ((2 * p + 3) * (2 * d * (p + 1))⁻¹))).sub
      (i2.const_mul (b * c * n * (2 * (p + 1))⁻¹ * (-d) ^ p))
  refine (main.congr_of_eventuallyEq ?_).congr_deriv ?_
  · filter_upwards [hC'] with x hx
    have u0 : (1 + c * x) ^ p ≠ 0 := (Real.rpow_pos_of_pos (by linarith) p).ne'
    have w0 : (-1 + c * x) ^ p ≠ 0 := (Real.rpow_pos_of_pos (by linarith) p).ne'
    simp only [Pi.mul_apply, Pi.add_apply, Pi.sub_apply, id]
    rw [qsplit hx hdk]
    generalize (1 + c * x) ^ p = u at u0 ⊢
    generalize (-1 + c * x) ^ p = w at w0 ⊢
    field_simp
    ring
  · have u0 : √(1 + c * t) ≠ 0 := Real.sqrt_ne_zero'.2 hU0
    have w0 : √(-1 + c * t) ≠ 0 := Real.sqrt_ne_zero'.2 hW0
    have U0 : (1 + c * t) ^ p ≠ 0 := (Real.rpow_pos_of_pos hU0 p).ne'
    have W0 : (-1 + c * t) ^ p ≠ 0 := (Real.rpow_pos_of_pos hW0 p).ne'
    have hu := Real.sq_sqrt hU0.le
    have hw := Real.sq_sqrt hW0.le
    have hq : 1 - c ^ 2 * t ^ 2 ≠ 0 := (show 1 - c ^ 2 * t ^ 2 < 0 by nlinarith).ne
    simp only [Pi.mul_apply, id]
    rw [Real.rpow_add_one hQ0, half_pow' hU0, half_pow' hW0, qsplit ht hdk]
    field_simp
    ring_nf
    linear_combination (-(c * t * b * n * (a + b * Real.arcosh (c * t)) ^ (-1 + n) *
      √(-1 + c * t) ^ 2)) * hu +
      (-(c * t * b * n * (a + b * Real.arcosh (c * t)) ^ (-1 + n) * (1 + c * t))) * hw

/-- 7.2.3 #13, recurrence for `(d1 + e1 x)^p (d2 + e2 x)^p` with `p < -1`, `p ≠ -3/2`: the same
splitting as #9. -/
theorem rubi723r13_holdsF_real : Rubi.Section7_2_3.rubi723r13.HoldsF .real := by
  have K := PowerCalc.real
  change AntiderivRecHoldsF Interp.real PowerExt.real "x" Rubi.Section7_2_3.rubi723r13.conditions
    Rubi.Section7_2_3.rubi723r13.body Rubi.Section7_2_3.rubi723r13.result
      Rubi.Section7_2_3.rubi723r13.integrals
  intro env hcs t hF
  simp [Rubi.Section7_2_3.rubi723r13, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d1" = d1, env "d2" = d2, env "e1" = e1,
    env "e2" = e2, env "n" = n, env "p" = p at *
  simp only [K.pow_neg_one] at *
  simp only [pow_r, def_r, atd_r, lt_r] at *
  obtain ⟨⟨hQ1, hQ2⟩, hC, hA⟩ := hF
  obtain ⟨he1, he2, hn, hp, hp3⟩ := hcs
  change 0 < n at hn
  change p < -1 at hp
  subst he1 he2
  have ht := one_lt_of_ev hC
  have hC' : ∀ᶠ x in 𝓝 t, 1 < c * x :=
    ((by fun_prop : Continuous fun x : ℝ => c * x).tendsto t).eventually (lt_mem_nhds ht)
  have f1 : ∀ x, d1 + c * d1 * x = d1 * (1 + c * x) := fun x => by ring
  have f2 : ∀ x, d2 + -(c * d2) * x = -d2 * (-1 + c * x) := fun x => by ring
  have k1 : 0 < d1 ∨ ∃ k : ℤ, p = k := by
    rcases hQ1.self_of_nhds with h | h
    · left
      rw [f1] at h
      exact pos_of_mul_pos_left h (by linarith)
    · exact Or.inr h.2
  have k2 : 0 < -d2 ∨ ∃ k : ℤ, p = k := by
    rcases hQ2.self_of_nhds with h | h
    · left
      rw [f2] at h
      exact pos_of_mul_pos_left h (by linarith)
    · exact Or.inr h.2
  have q1 : d1 + c * d1 * t ≠ 0 := by
    rcases hQ1.self_of_nhds with h | h
    · exact h.ne'
    · exact h.1
  have q2 : d2 + -(c * d2) * t ≠ 0 := by
    rcases hQ2.self_of_nhds with h | h
    · exact h.ne'
    · exact h.1
  have l1 : ∀ x, 1 < c * x → (d1 + c * d1 * x) ^ p = d1 ^ p * (1 + c * x) ^ p := fun x hx => by
    rw [f1, lsplit (by linarith) k1]
  have l2 : ∀ x, 1 < c * x → (d2 + -(c * d2) * x) ^ p = (-d2) ^ p * (-1 + c * x) ^ p :=
    fun x hx => by rw [f2, lsplit (by linarith) k2]
  have hA1 : ∀ᶠ x in 𝓝 t, 0 < a + b * Real.arcosh (c * x) ∨
      a + b * Real.arcosh (c * x) ≠ 0 ∧ ∃ k : ℤ, n + -1 = ↑k :=
    hA.mono fun x h => h.imp_right fun h =>
      ⟨h.1, h.2.elim fun k hk => ⟨k - 1, by push_cast; linarith⟩⟩
  have hQ1' : ∀ᶠ x in 𝓝 t, 0 < d1 + c * d1 * x ∨ d1 + c * d1 * x ≠ 0 ∧ ∃ k : ℤ, p + 1 = ↑k :=
    hQ1.mono fun x h => h.imp_right fun h =>
      ⟨h.1, h.2.elim fun k hk => ⟨k + 1, by push_cast; linarith⟩⟩
  have hQ2' : ∀ᶠ x in 𝓝 t, 0 < d2 + -(c * d2) * x ∨
      d2 + -(c * d2) * x ≠ 0 ∧ ∃ k : ℤ, p + 1 = ↑k :=
    hQ2.mono fun x h => h.imp_right fun h =>
      ⟨h.1, h.2.elim fun k hk => ⟨k + 1, by push_cast; linarith⟩⟩
  have hUq : ∀ q : ℝ, ∀ᶠ x in 𝓝 t, 0 < 1 + c * x ∨ 1 + c * x ≠ 0 ∧ ∃ k : ℤ, q = ↑k :=
    fun q => hC'.mono fun x hx => Or.inl (by linarith)
  have hWq : ∀ q : ℝ, ∀ᶠ x in 𝓝 t, 0 < -1 + c * x ∨ -1 + c * x ≠ 0 ∧ ∃ k : ℤ, q = ↑k :=
    fun q => hC'.mono fun x hx => Or.inl (by linarith)
  have hU1 : ∀ᶠ x in 𝓝 t, ¬(1 + c * x) ^ p = 0 ∨ 0 < (1 + c * x) ^ p ∨
      (1 + c * x) ^ p ≠ 0 ∧ ∃ k : ℤ, (-1 : ℝ) = ↑k :=
    hC'.mono fun x hx => Or.inl (Real.rpow_pos_of_pos (by linarith) p).ne'
  have hW1 : ∀ᶠ x in 𝓝 t, ¬(-1 + c * x) ^ p = 0 ∨ 0 < (-1 + c * x) ^ p ∨
      (-1 + c * x) ^ p ≠ 0 ∧ ∃ k : ℤ, (-1 : ℝ) = ↑k :=
    hC'.mono fun x hx => Or.inl (Real.rpow_pos_of_pos (by linarith) p).ne'
  have hp1 : p + 1 ≠ 0 := by linarith
  have hd1 : d1 ≠ 0 := by
    rintro rfl
    simp at q1
  have hd2' : d2 ≠ 0 := by
    rintro rfl
    simp at q2
  refine ⟨?_, fun Φ i1 i2 => ⟨?_, ?_⟩⟩
  · repeat' apply And.intro
    all_goals first | assumption | exact hUq _ | exact hWq _
  · repeat' apply And.intro
    all_goals first | assumption | exact hUq _ | exact hWq _ | (left; simp [hd1, hd2', hp1])
  have hU0 : 0 < 1 + c * t := by linarith
  have hW0 : 0 < -1 + c * t := by linarith
  have hA0 : a + b * Real.arcosh (c * t) ≠ 0 := by
    rcases hA.self_of_nhds with h | h
    · exact h.ne'
    · exact h.1
  have dQ1 : HasDerivAt (fun x => d1 + c * d1 * x) (c * d1) t := by
    simpa using ((hasDerivAt_id t).const_mul (c * d1)).const_add d1
  have dQ2 : HasDerivAt (fun x => d2 + -(c * d2) * x) (-(c * d2)) t := by
    simpa using ((hasDerivAt_id t).const_mul (-(c * d2))).const_add d2
  have dP1 := dQ1.rpow_const (p := p + 1) (Or.inl q1)
  have dP2 := dQ2.rpow_const (p := p + 1) (Or.inl q2)
  have dP := (((arcosh_d ht).const_mul b).const_add a).rpow_const (p := n) (Or.inl hA0)
  simp only [sub_eq_add_neg, add_neg_cancel_right] at dP1 dP2 dP
  have main := ((((((hasDerivAt_id t).mul dP1).mul dP2).mul dP).const_mul
    (-(2 * d1 * d2 * (p + 1))⁻¹)).add (i1.const_mul ((2 * p + 3) * (2 * d1 * d2 * (p + 1))⁻¹))).sub
      (i2.const_mul (b * c * n * (2 * (p + 1))⁻¹ * (d1 ^ p * (-d2) ^ p)))
  refine (main.congr_of_eventuallyEq ?_).congr_deriv ?_
  · filter_upwards [hC'] with x hx
    have u0 : (1 + c * x) ^ p ≠ 0 := (Real.rpow_pos_of_pos (by linarith) p).ne'
    have w0 : (-1 + c * x) ^ p ≠ 0 := (Real.rpow_pos_of_pos (by linarith) p).ne'
    simp only [Pi.mul_apply, Pi.add_apply, Pi.sub_apply, id]
    rw [l1 x hx, l2 x hx]
    generalize (1 + c * x) ^ p = u at u0 ⊢
    generalize (-1 + c * x) ^ p = w at w0 ⊢
    field_simp
    ring
  · have hd2 : -d2 ≠ 0 := neg_ne_zero.2 hd2'
    have u0 : √(1 + c * t) ≠ 0 := Real.sqrt_ne_zero'.2 hU0
    have w0 : √(-1 + c * t) ≠ 0 := Real.sqrt_ne_zero'.2 hW0
    have U0 : (1 + c * t) ^ p ≠ 0 := (Real.rpow_pos_of_pos hU0 p).ne'
    have W0 : (-1 + c * t) ^ p ≠ 0 := (Real.rpow_pos_of_pos hW0 p).ne'
    have U1 : 1 + c * t ≠ 0 := hU0.ne'
    have W1 : -1 + c * t ≠ 0 := hW0.ne'
    have hu := Real.sq_sqrt hU0.le
    have hw := Real.sq_sqrt hW0.le
    simp only [Pi.mul_apply, id]
    rw [Real.rpow_add_one q1, Real.rpow_add_one q2, half_pow' hU0, half_pow' hW0, l1 t ht, l2 t ht,
      f1, f2]
    field_simp
    ring_nf
    linear_combination (-(d1 ^ p * (-d2) ^ p * c * t * b * n * (a + b * Real.arcosh (c *
      t)) ^ (-1 + n) *
      √(-1 + c * t) ^ 2)) * hu +
      (-(d1 ^ p * (-d2) ^ p * c * t * b * n * (a + b * Real.arcosh (c * t)) ^ (-1 + n) *
        (1 + c * t))) * hw

/-- 7.2.3 #10, recurrence for `(d + e x²)^(-3/2)`: the base is positive, so `d < 0`. -/
theorem rubi723r10_holdsF_real : Rubi.Section7_2_3.rubi723r10.HoldsF .real := by
  have K := PowerCalc.real
  change AntiderivRecHoldsF Interp.real PowerExt.real "x" Rubi.Section7_2_3.rubi723r10.conditions
    Rubi.Section7_2_3.rubi723r10.body Rubi.Section7_2_3.rubi723r10.result
      Rubi.Section7_2_3.rubi723r10.integrals
  intro env hcs t hF
  simp [Rubi.Section7_2_3.rubi723r10, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "n" = n at *
  simp only [K.pow_neg_one, K.pow_two] at *
  simp only [pow_r, def_r, atd_r, lt_r, root_r, rootDef_r] at *
  obtain ⟨⟨hC, hA⟩, hQd, -⟩ := hF
  obtain ⟨hce, hn⟩ := hcs
  change 0 < n at hn
  have ht := one_lt_of_ev hC
  have hC' : ∀ᶠ x in 𝓝 t, 1 < c * x :=
    ((by fun_prop : Continuous fun x : ℝ => c * x).tendsto t).eventually (lt_mem_nhds ht)
  have he : e = -(c ^ 2 * d) := by linarith
  subst he
  have hQp : ∀ᶠ x in 𝓝 t, 0 < d + -(c ^ 2 * d) * x ^ 2 := hQd.mono fun x h => pos_of_three_halves h
  have hd : d < 0 := by
    have h0 := hQp.self_of_nhds
    by_contra h
    have h := not_lt.1 h
    nlinarith [mul_nonneg h (show (0 : ℝ) ≤ (c * t) ^ 2 - 1 by nlinarith)]
  have key : ∀ x, 1 < c * x →
      √(d + -(c ^ 2 * d) * x ^ 2) = √(-d) * (√(1 + c * x) * √(-1 + c * x)) := by
    intro x hx
    rw [show d + -(c ^ 2 * d) * x ^ 2 = -d * ((1 + c * x) * (-1 + c * x)) by ring,
      Real.sqrt_mul (by linarith), Real.sqrt_mul (by linarith)]
  have hA1 : ∀ᶠ x in 𝓝 t, 0 < a + b * Real.arcosh (c * x) ∨
      a + b * Real.arcosh (c * x) ≠ 0 ∧ ∃ k : ℤ, n + -1 = ↑k :=
    hA.mono fun x h => h.imp_right fun h =>
      ⟨h.1, h.2.elim fun k hk => ⟨k - 1, by push_cast; linarith⟩⟩
  have hq1 : ∀ᶠ x in 𝓝 t, ¬1 + -(c ^ 2 * x ^ 2) = 0 ∨ 0 < 1 + -(c ^ 2 * x ^ 2) ∨
      1 + -(c ^ 2 * x ^ 2) ≠ 0 ∧ ∃ k : ℤ, (-1 : ℝ) = ↑k :=
    hC'.mono fun x hx => Or.inl (show 1 + -(c ^ 2 * x ^ 2) < 0 by nlinarith).ne
  have hR : ∀ᶠ x in 𝓝 t, 0 ≤ d + -(c ^ 2 * d) * x ^ 2 := hQp.mono fun x h => h.le
  have hdQ : ∀ᶠ x in 𝓝 t, ¬d = 0 ∧ ¬√(d + -(c ^ 2 * d) * x ^ 2) = 0 ∨
      0 < d * √(d + -(c ^ 2 * d) * x ^ 2) ∨
        d * √(d + -(c ^ 2 * d) * x ^ 2) ≠ 0 ∧ ∃ k : ℤ, (-1 : ℝ) = ↑k :=
    hQp.mono fun x h => Or.inl ⟨hd.ne, (Real.sqrt_pos.2 h).ne'⟩
  have hd' : ¬d = 0 ∨ 0 < d ∨ d ≠ 0 ∧ ∃ k : ℤ, (-1 : ℝ) = ↑k := Or.inl hd.ne
  have r1 : ∀ᶠ x in 𝓝 t, 0 ≤ 1 + c * x := hC'.mono fun x hx => by linarith
  have r2 : ∀ᶠ x in 𝓝 t, 0 ≤ -1 + c * x := hC'.mono fun x hx => by linarith
  have hsq : ∀ᶠ x in 𝓝 t, ¬√(d + -(c ^ 2 * d) * x ^ 2) = 0 ∨ 0 < √(d + -(c ^ 2 * d) * x ^ 2) ∨
      √(d + -(c ^ 2 * d) * x ^ 2) ≠ 0 ∧ ∃ k : ℤ, (-1 : ℝ) = ↑k :=
    hQp.mono fun x h => Or.inl (Real.sqrt_pos.2 h).ne'
  refine ⟨?_, fun Φ i1 => ⟨?_, ?_⟩⟩
  · repeat' apply And.intro
    all_goals assumption
  · repeat' apply And.intro
    all_goals assumption
  have hQt := hQp.self_of_nhds
  have hA0 : a + b * Real.arcosh (c * t) ≠ 0 := by
    rcases hA.self_of_nhds with h | h
    · exact h.ne'
    · exact h.1
  have dQ : HasDerivAt (fun x => d + -(c ^ 2 * d) * x ^ 2) (-(c ^ 2 * d) * (2 * t)) t := by
    refine (((hasDerivAt_pow 2 t).const_mul (-(c ^ 2 * d))).const_add d).congr_deriv ?_
    push_cast
    ring
  have hs0 : d * √(d + -(c ^ 2 * d) * t ^ 2) ≠ 0 := mul_ne_zero hd.ne (Real.sqrt_pos.2 hQt).ne'
  have dS := ((dQ.sqrt hQt.ne').const_mul d).inv hs0
  have dP := (((arcosh_d ht).const_mul b).const_add a).rpow_const (p := n) (Or.inl hA0)
  simp only [sub_eq_add_neg] at dP
  have main := (((hasDerivAt_id t).mul dP).mul dS).add (i1.const_mul (b * c * n * d⁻¹ * (√(-d))⁻¹))
  have hk : √(-d) ≠ 0 := Real.sqrt_ne_zero'.2 (by linarith)
  refine (main.congr_of_eventuallyEq ?_).congr_deriv ?_
  · filter_upwards [hC'] with x hx
    have u0 : √(1 + c * x) ≠ 0 := Real.sqrt_ne_zero'.2 (by linarith)
    have w0 : √(-1 + c * x) ≠ 0 := Real.sqrt_ne_zero'.2 (by linarith)
    simp only [Pi.mul_apply, Pi.add_apply, Pi.inv_apply, id]
    rw [key x hx]
    generalize √(1 + c * x) = u at u0 ⊢
    generalize √(-1 + c * x) = w at w0 ⊢
    field_simp
  · have e32 : (d + -(c ^ 2 * d) * t ^ 2) ^ (3 * 2⁻¹ : ℝ) =
        (d + -(c ^ 2 * d) * t ^ 2) * √(d + -(c ^ 2 * d) * t ^ 2) := by
      rw [show (3 : ℝ) * 2⁻¹ = 1 + 1 / 2 by norm_num, Real.rpow_add hQt, Real.rpow_one,
        Real.sqrt_eq_rpow]
    have hU0 : 0 < 1 + c * t := by linarith
    have hW0 : 0 < -1 + c * t := by linarith
    have u0 : √(1 + c * t) ≠ 0 := Real.sqrt_ne_zero'.2 hU0
    have w0 : √(-1 + c * t) ≠ 0 := Real.sqrt_ne_zero'.2 hW0
    have hu := Real.sq_sqrt hU0.le
    have hw := Real.sq_sqrt hW0.le
    have hq : 1 + -(c ^ 2 * t ^ 2) ≠ 0 := (show 1 + -(c ^ 2 * t ^ 2) < 0 by nlinarith).ne
    have hq' : 1 - c ^ 2 * t ^ 2 ≠ 0 := (show 1 - c ^ 2 * t ^ 2 < 0 by nlinarith).ne
    have hd0 : d ≠ 0 := hd.ne
    have hk2 := Real.sq_sqrt (show (0 : ℝ) ≤ -d by linarith)
    simp only [Pi.mul_apply, Pi.inv_apply, id]
    rw [e32, key t ht]
    have hs : √(1 + c * t) ^ 2 * √(-1 + c * t) ^ 2 = c ^ 2 * t ^ 2 - 1 := by
      rw [hu, hw]
      ring
    field_simp
    ring_nf
    linear_combination (c * t * b * n * (a + b * Real.arcosh (c * t)) ^ (-1 + n) * √(1 + c * t) *
      √(-1 + c * t) * √(-d) ^ 2 - c ^ 2 * t ^ 2 * (a + b * Real.arcosh (c * t)) ^ n *
        √(-d) ^ 2) * hs -
      c ^ 2 * t ^ 2 * (a + b * Real.arcosh (c * t)) ^ n * (c ^ 2 * t ^ 2 - 1) * hk2

/-- 7.2.3 #11, recurrence for `(d1 + e1 x)^(-3/2) (d2 + e2 x)^(-3/2)`: both bases are positive. -/
theorem rubi723r11_holdsF_real : Rubi.Section7_2_3.rubi723r11.HoldsF .real := by
  have K := PowerCalc.real
  change AntiderivRecHoldsF Interp.real PowerExt.real "x" Rubi.Section7_2_3.rubi723r11.conditions
    Rubi.Section7_2_3.rubi723r11.body Rubi.Section7_2_3.rubi723r11.result
      Rubi.Section7_2_3.rubi723r11.integrals
  intro env hcs t hF
  simp [Rubi.Section7_2_3.rubi723r11, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d1" = d1, env "d2" = d2, env "e1" = e1,
    env "e2" = e2, env "n" = n at *
  simp only [K.pow_neg_one, K.pow_two] at *
  simp only [pow_r, def_r, atd_r, lt_r, root_r, rootDef_r] at *
  obtain ⟨⟨hC, hA⟩, ⟨hQd1, hQd2⟩, -⟩ := hF
  obtain ⟨he1, he2, hn⟩ := hcs
  change 0 < n at hn
  subst he1 he2
  have ht := one_lt_of_ev hC
  have hC' : ∀ᶠ x in 𝓝 t, 1 < c * x :=
    ((by fun_prop : Continuous fun x : ℝ => c * x).tendsto t).eventually (lt_mem_nhds ht)
  have hQ1 : ∀ᶠ x in 𝓝 t, 0 < d1 + c * d1 * x := hQd1.mono fun x h => pos_of_three_halves h
  have hQ2 : ∀ᶠ x in 𝓝 t, 0 < d2 + -(c * d2) * x := hQd2.mono fun x h => pos_of_three_halves h
  have hd1 : 0 < d1 := by
    have h0 := hQ1.self_of_nhds
    rw [show d1 + c * d1 * t = d1 * (1 + c * t) by ring] at h0
    exact pos_of_mul_pos_left h0 (by linarith)
  have hd2 : 0 < -d2 := by
    have h0 := hQ2.self_of_nhds
    rw [show d2 + -(c * d2) * t = -d2 * (-1 + c * t) by ring] at h0
    exact pos_of_mul_pos_left h0 (by linarith)
  have key1 : ∀ x, 1 < c * x → √(d1 + c * d1 * x) = √d1 * √(1 + c * x) := by
    intro x hx
    rw [show d1 + c * d1 * x = d1 * (1 + c * x) by ring, Real.sqrt_mul hd1.le]
  have key2 : ∀ x, 1 < c * x → √(d2 + -(c * d2) * x) = √(-d2) * √(-1 + c * x) := by
    intro x hx
    rw [show d2 + -(c * d2) * x = -d2 * (-1 + c * x) by ring, Real.sqrt_mul hd2.le]
  have hA1 : ∀ᶠ x in 𝓝 t, 0 < a + b * Real.arcosh (c * x) ∨
      a + b * Real.arcosh (c * x) ≠ 0 ∧ ∃ k : ℤ, n + -1 = ↑k :=
    hA.mono fun x h => h.imp_right fun h =>
      ⟨h.1, h.2.elim fun k hk => ⟨k - 1, by push_cast; linarith⟩⟩
  have hq1 : ∀ᶠ x in 𝓝 t, ¬1 + -(c ^ 2 * x ^ 2) = 0 ∨ 0 < 1 + -(c ^ 2 * x ^ 2) ∨
      1 + -(c ^ 2 * x ^ 2) ≠ 0 ∧ ∃ k : ℤ, (-1 : ℝ) = ↑k :=
    hC'.mono fun x hx => Or.inl (show 1 + -(c ^ 2 * x ^ 2) < 0 by nlinarith).ne
  have hR1 : ∀ᶠ x in 𝓝 t, 0 ≤ d1 + c * d1 * x := hQ1.mono fun x h => h.le
  have hR2 : ∀ᶠ x in 𝓝 t, 0 ≤ d2 + -(c * d2) * x := hQ2.mono fun x h => h.le
  have hd2' : d2 ≠ 0 := by linarith
  have hdQ : ∀ᶠ x in 𝓝 t,
      ((¬d1 = 0 ∧ ¬d2 = 0) ∧ ¬√(d1 + c * d1 * x) = 0) ∧ ¬√(d2 + -(c * d2) * x) = 0 ∨
        0 < d1 * d2 * √(d1 + c * d1 * x) * √(d2 + -(c * d2) * x) ∨
          d1 * d2 * √(d1 + c * d1 * x) * √(d2 + -(c * d2) * x) ≠ 0 ∧ ∃ k : ℤ, (-1 : ℝ) = ↑k :=
    (hQ1.and hQ2).mono fun x h => Or.inl ⟨⟨⟨hd1.ne', hd2'⟩, (Real.sqrt_pos.2 h.1).ne'⟩,
      (Real.sqrt_pos.2 h.2).ne'⟩
  have hd' : ¬d1 = 0 ∧ ¬d2 = 0 ∨ 0 < d1 * d2 ∨ d1 * d2 ≠ 0 ∧ ∃ k : ℤ, (-1 : ℝ) = ↑k :=
    Or.inl ⟨hd1.ne', hd2'⟩
  have r1 : ∀ᶠ x in 𝓝 t, 0 ≤ 1 + c * x := hC'.mono fun x hx => by linarith
  have r2 : ∀ᶠ x in 𝓝 t, 0 ≤ -1 + c * x := hC'.mono fun x hx => by linarith
  have hs1 : ∀ᶠ x in 𝓝 t, ¬√(d1 + c * d1 * x) = 0 ∨ 0 < √(d1 + c * d1 * x) ∨
      √(d1 + c * d1 * x) ≠ 0 ∧ ∃ k : ℤ, (-1 : ℝ) = ↑k :=
    hQ1.mono fun x h => Or.inl (Real.sqrt_pos.2 h).ne'
  have hs2 : ∀ᶠ x in 𝓝 t, ¬√(d2 + -(c * d2) * x) = 0 ∨ 0 < √(d2 + -(c * d2) * x) ∨
      √(d2 + -(c * d2) * x) ≠ 0 ∧ ∃ k : ℤ, (-1 : ℝ) = ↑k :=
    hQ2.mono fun x h => Or.inl (Real.sqrt_pos.2 h).ne'
  refine ⟨?_, fun Φ i1 => ⟨?_, ?_⟩⟩
  · repeat' apply And.intro
    all_goals assumption
  · repeat' apply And.intro
    all_goals assumption
  have q1 := hQ1.self_of_nhds
  have q2 := hQ2.self_of_nhds
  have hA0 : a + b * Real.arcosh (c * t) ≠ 0 := by
    rcases hA.self_of_nhds with h | h
    · exact h.ne'
    · exact h.1
  have dQ1 : HasDerivAt (fun x => d1 + c * d1 * x) (c * d1) t := by
    simpa using ((hasDerivAt_id t).const_mul (c * d1)).const_add d1
  have dQ2 : HasDerivAt (fun x => d2 + -(c * d2) * x) (-(c * d2)) t := by
    simpa using ((hasDerivAt_id t).const_mul (-(c * d2))).const_add d2
  have hs0 : d1 * d2 * √(d1 + c * d1 * t) * √(d2 + -(c * d2) * t) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero hd1.ne' hd2') (Real.sqrt_pos.2 q1).ne')
      (Real.sqrt_pos.2 q2).ne'
  have dS := ((((dQ1.sqrt q1.ne').const_mul (d1 * d2)).mul (dQ2.sqrt q2.ne'))).inv
    (by simpa [mul_assoc] using hs0)
  have dP := (((arcosh_d ht).const_mul b).const_add a).rpow_const (p := n) (Or.inl hA0)
  simp only [sub_eq_add_neg] at dP
  have main := (((hasDerivAt_id t).mul dP).mul dS).add
    (i1.const_mul (b * c * n * (d1 * d2)⁻¹ * ((√d1)⁻¹ * (√(-d2))⁻¹)))
  have k1 : √d1 ≠ 0 := Real.sqrt_ne_zero'.2 hd1
  have k2 : √(-d2) ≠ 0 := Real.sqrt_ne_zero'.2 hd2
  refine (main.congr_of_eventuallyEq ?_).congr_deriv ?_
  · filter_upwards [hC'] with x hx
    have u0 : √(1 + c * x) ≠ 0 := Real.sqrt_ne_zero'.2 (by linarith)
    have w0 : √(-1 + c * x) ≠ 0 := Real.sqrt_ne_zero'.2 (by linarith)
    simp only [Pi.mul_apply, Pi.add_apply, Pi.inv_apply, id]
    rw [key1 x hx, key2 x hx]
    generalize √(1 + c * x) = u at u0 ⊢
    generalize √(-1 + c * x) = w at w0 ⊢
    field_simp
  · have e32 : ∀ u : ℝ, 0 < u → u ^ (3 * 2⁻¹ : ℝ) = u * √u := fun u hu => by
      rw [show (3 : ℝ) * 2⁻¹ = 1 + 1 / 2 by norm_num, Real.rpow_add hu, Real.rpow_one,
        Real.sqrt_eq_rpow]
    have hU0 : 0 < 1 + c * t := by linarith
    have hW0 : 0 < -1 + c * t := by linarith
    have u0 : √(1 + c * t) ≠ 0 := Real.sqrt_ne_zero'.2 hU0
    have w0 : √(-1 + c * t) ≠ 0 := Real.sqrt_ne_zero'.2 hW0
    have hu := Real.sq_sqrt hU0.le
    have hw := Real.sq_sqrt hW0.le
    have hq : 1 + -(c ^ 2 * t ^ 2) ≠ 0 := (show 1 + -(c ^ 2 * t ^ 2) < 0 by nlinarith).ne
    have hk1 := Real.sq_sqrt hd1.le
    have hk2 := Real.sq_sqrt hd2.le
    have U1 : 1 + c * t ≠ 0 := hU0.ne'
    have W1 : -1 + c * t ≠ 0 := hW0.ne'
    simp only [Pi.mul_apply, Pi.inv_apply, id]
    rw [e32 _ q1, e32 _ q2, key1 t ht, key2 t ht,
      show d1 + c * d1 * t = d1 * (1 + c * t) by ring,
      show d2 + -(c * d2) * t = -d2 * (-1 + c * t) by ring]
    have hu3 : √(1 + c * t) ^ 3 = (1 + c * t) * √(1 + c * t) := by rw [pow_succ, hu]
    have hw3 : √(-1 + c * t) ^ 3 = (-1 + c * t) * √(-1 + c * t) := by rw [pow_succ, hw]
    field_simp
    ring_nf
    simp only [hu3, hw3, hu, hw, hk1, hk2]
    ring_nf

end OSR.Rubi.Section7_2_3StatedArccosh
