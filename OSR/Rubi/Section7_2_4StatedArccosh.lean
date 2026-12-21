module

public import OSR.FractionalPower.Functions
public import OSR.Rubi.Stated.Section7_2_4

@[expose] public section

/-! # RUBI 7.2.4: `(f x)^m (d + e x²)^p (a + b arcosh (c x))^n`, mechanically stated rules

Proofs over `ℝ` under `fractional_powers/1` of rules stated in `OSR/Rubi/Stated/`. The real `arcosh`
is defined on `[1, ∞)`, so an integrand defined near `x` has `1 < c x` there; with `c² d + e = 0`
(or `e1 = c d1`, `e2 = -c d2`) the powers of `d + e x²` split into a constant times powers of
`1 + c x` and `-1 + c x`, and the ratios in the results are constant. -/

namespace OSR.Rubi.Section7_2_4StatedArccosh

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

/-- 7.2.4 #14, recurrence for single factor, `p > 0`, `m < -1`: `(f x)^m √(d + e x²)
  (a + b arcosh(c x))^n`. -/
theorem rubi724r14_holdsF_real : Rubi.Section7_2_4.rubi724r14.HoldsF .real := by
  have K := PowerCalc.real
  change AntiderivRecHoldsF Interp.real PowerExt.real "x" Rubi.Section7_2_4.rubi724r14.conditions
    Rubi.Section7_2_4.rubi724r14.body Rubi.Section7_2_4.rubi724r14.result
      Rubi.Section7_2_4.rubi724r14.integrals
  intro env hcs t hF
  simp [Rubi.Section7_2_4.rubi724r14, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f,
    env "m" = m, env "n" = n, env "p" = p at *
  simp only [K.pow_neg_one, K.pow_two] at *
  simp only [pow_r, def_r, atd_r, lt_r] at *
  obtain ⟨⟨hF0, hQ⟩, hC, hA⟩ := hF
  obtain ⟨hce, hn, hp, hm⟩ := hcs
  change 0 < n at hn
  change 0 < p at hp
  change m < -1 at hm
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
  have hfx0 : f * t ≠ 0 := by
    rcases hF0.self_of_nhds with h | h
    · exact h.ne'
    · exact h.1
  have hf0 : f ≠ 0 := left_ne_zero_of_mul hfx0
  have hm1 : m + 1 ≠ 0 := by linarith
  have hFj : ∀ j : ℤ, ∀ᶠ x in 𝓝 t, 0 < f * x ∨ f * x ≠ 0 ∧ ∃ k : ℤ, m + j = ↑k := fun j =>
    hF0.mono fun x h => h.imp_right fun h =>
      ⟨h.1, h.2.elim fun k hk => ⟨k + j, by push_cast; linarith⟩⟩
  have hF1 : ∀ᶠ x in 𝓝 t, 0 < f * x ∨ f * x ≠ 0 ∧ ∃ k : ℤ, m + 1 = ↑k := by
    simpa using hFj 1
  have hF2 : ∀ᶠ x in 𝓝 t, 0 < f * x ∨ f * x ≠ 0 ∧ ∃ k : ℤ, m + 2 = ↑k := by
    simpa using hFj 2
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
  refine ⟨?_, fun Φ i1 i2 => ⟨?_, ?_⟩⟩
  · repeat' apply And.intro
    all_goals first | assumption | exact hUq _ | exact hWq _
  · repeat' apply And.intro
    all_goals first | assumption | exact hUq _ | exact hWq _ | (left; simp [hf0, hm1])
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
  have dF : HasDerivAt (fun x => f * x) f t := by simpa using (hasDerivAt_id t).const_mul f
  have dFm := dF.rpow_const (p := m + 1) (Or.inl hfx0)
  have dQp := dQ.rpow_const (p := p) (Or.inl hQ0)
  have dP := (((arcosh_d ht).const_mul b).const_add a).rpow_const (p := n) (Or.inl hA0)
  simp only [sub_eq_add_neg, add_neg_cancel_right] at dFm dQp dP
  have main := ((((dFm.mul dQp).mul dP).const_mul (f * (m + 1))⁻¹).sub
    (i1.const_mul (2 * -(c ^ 2 * d) * p * (f ^ 2 * (m + 1))⁻¹))).sub
      (i2.const_mul (b * c * n * (f * (m + 1))⁻¹ * (-d) ^ p))
  refine (main.congr_of_eventuallyEq ?_).congr_deriv ?_
  · filter_upwards [hC'] with x hx
    have u0 : (1 + c * x) ^ p ≠ 0 := (Real.rpow_pos_of_pos (by linarith) p).ne'
    have w0 : (-1 + c * x) ^ p ≠ 0 := (Real.rpow_pos_of_pos (by linarith) p).ne'
    simp only [Pi.mul_apply, Pi.sub_apply]
    rw [qsplit hx hdk]
    generalize (1 + c * x) ^ p = u at u0 ⊢
    generalize (-1 + c * x) ^ p = w at w0 ⊢
    field_simp
    ring
  · have eQ : (d + -(c ^ 2 * d) * t ^ 2) ^ (p + -1) =
        (d + -(c ^ 2 * d) * t ^ 2) ^ p / (d + -(c ^ 2 * d) * t ^ 2) := by
      rw [← sub_eq_add_neg, Real.rpow_sub_one hQ0]
    have eF1 : (f * t) ^ (m + 1) = (f * t) ^ m * (f * t) := Real.rpow_add_one hfx0 m
    have eF2 : (f * t) ^ (m + 2) = (f * t) ^ m * (f * t) * (f * t) := by
      rw [show m + 2 = m + 1 + 1 by ring, Real.rpow_add_one hfx0, eF1]
    have u0 : √(1 + c * t) ≠ 0 := Real.sqrt_ne_zero'.2 hU0
    have w0 : √(-1 + c * t) ≠ 0 := Real.sqrt_ne_zero'.2 hW0
    have hu := Real.sq_sqrt hU0.le
    have hw := Real.sq_sqrt hW0.le
    have U0 : (1 + c * t) ^ p ≠ 0 := (Real.rpow_pos_of_pos hU0 p).ne'
    have W0 : (-1 + c * t) ^ p ≠ 0 := (Real.rpow_pos_of_pos hW0 p).ne'
    have hq : 1 - c ^ 2 * t ^ 2 ≠ 0 := (show 1 - c ^ 2 * t ^ 2 < 0 by nlinarith).ne
    have hd0 : d ≠ 0 := by
      rintro rfl
      simp at hQ0
    simp only [Pi.mul_apply]
    rw [eQ, eF2, eF1, half_pow hU0, half_pow hW0, qsplit ht hdk]
    field_simp
    ring_nf

/-- 7.2.4 #15, recurrence for two factors, `p > 0`, `m < -1`: `(f x)^m √(d1 + e1 x) √(d2 + e2 x)
  (a + b arcosh(c x))^n`. -/
theorem rubi724r15_holdsF_real : Rubi.Section7_2_4.rubi724r15.HoldsF .real := by
  have K := PowerCalc.real
  change AntiderivRecHoldsF Interp.real PowerExt.real "x" Rubi.Section7_2_4.rubi724r15.conditions
    Rubi.Section7_2_4.rubi724r15.body Rubi.Section7_2_4.rubi724r15.result
      Rubi.Section7_2_4.rubi724r15.integrals
  intro env hcs t hF
  simp [Rubi.Section7_2_4.rubi724r15, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d1" = d1, env "d2" = d2, env "e1" = e1,
    env "e2" = e2, env "f" = f, env "m" = m, env "n" = n, env "p" = p at *
  simp only [K.pow_neg_one, K.pow_two] at *
  simp only [pow_r, def_r, atd_r, lt_r] at *
  obtain ⟨⟨⟨hF0, hQ1⟩, hQ2⟩, hC, hA⟩ := hF
  obtain ⟨he1, he2, hn, hp, hm⟩ := hcs
  change 0 < n at hn
  change 0 < p at hp
  change m < -1 at hm
  have hfx0 : f * t ≠ 0 := by
    rcases hF0.self_of_nhds with h | h
    · exact h.ne'
    · exact h.1
  have hf0 : f ≠ 0 := left_ne_zero_of_mul hfx0
  have hm1 : m + 1 ≠ 0 := by linarith
  have hFj : ∀ j : ℤ, ∀ᶠ x in 𝓝 t, 0 < f * x ∨ f * x ≠ 0 ∧ ∃ k : ℤ, m + j = ↑k := fun j =>
    hF0.mono fun x h => h.imp_right fun h =>
      ⟨h.1, h.2.elim fun k hk => ⟨k + j, by push_cast; linarith⟩⟩
  have hF1 : ∀ᶠ x in 𝓝 t, 0 < f * x ∨ f * x ≠ 0 ∧ ∃ k : ℤ, m + 1 = ↑k := by
    simpa using hFj 1
  have hF2 : ∀ᶠ x in 𝓝 t, 0 < f * x ∨ f * x ≠ 0 ∧ ∃ k : ℤ, m + 2 = ↑k := by
    simpa using hFj 2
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
  refine ⟨?_, fun Φ i1 i2 => ⟨?_, ?_⟩⟩
  · repeat' apply And.intro
    all_goals first | assumption | exact hUq _ | exact hWq _
  · repeat' apply And.intro
    all_goals first | assumption | exact hUq _ | exact hWq _ | (left; simp [hf0, hm1])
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
  have dF : HasDerivAt (fun x => f * x) f t := by simpa using (hasDerivAt_id t).const_mul f
  have dFm := dF.rpow_const (p := m + 1) (Or.inl hfx0)
  have dP1 := dQ1.rpow_const (p := p) (Or.inl q1)
  have dP2 := dQ2.rpow_const (p := p) (Or.inl q2)
  have dP := (((arcosh_d ht).const_mul b).const_add a).rpow_const (p := n) (Or.inl hA0)
  simp only [sub_eq_add_neg, add_neg_cancel_right] at dFm dP1 dP2 dP
  have main := (((((dFm.mul dP1).mul dP2).mul dP).const_mul (f * (m + 1))⁻¹).sub
    (i1.const_mul (2 * (c * d1) * -(c * d2) * p * (f ^ 2 * (m + 1))⁻¹))).sub
      (i2.const_mul (b * c * n * (f * (m + 1))⁻¹ * (d1 ^ p * (-d2) ^ p)))
  refine (main.congr_of_eventuallyEq ?_).congr_deriv ?_
  · filter_upwards [hC'] with x hx
    have u0 : (1 + c * x) ^ p ≠ 0 := (Real.rpow_pos_of_pos (by linarith) p).ne'
    have w0 : (-1 + c * x) ^ p ≠ 0 := (Real.rpow_pos_of_pos (by linarith) p).ne'
    simp only [Pi.mul_apply, Pi.sub_apply]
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
    have hd2' : d2 ≠ 0 := fun h => hd2 (by rw [h, neg_zero])
    have e1 : (d1 + c * d1 * t) ^ (p + -1) = d1 ^ p * (1 + c * t) ^ p / (d1 * (1 + c * t)) := by
      rw [← sub_eq_add_neg, Real.rpow_sub_one q1, l1 t ht, f1]
    have e2 : (d2 + -(c * d2) * t) ^ (p + -1) =
        (-d2) ^ p * (-1 + c * t) ^ p / (-d2 * (-1 + c * t)) := by
      rw [← sub_eq_add_neg, Real.rpow_sub_one q2, l2 t ht, f2]
    have eF1 : (f * t) ^ (m + 1) = (f * t) ^ m * (f * t) := Real.rpow_add_one hfx0 m
    have eF2 : (f * t) ^ (m + 2) = (f * t) ^ m * (f * t) * (f * t) := by
      rw [show m + 2 = m + 1 + 1 by ring, Real.rpow_add_one hfx0, eF1]
    have u0 : √(1 + c * t) ≠ 0 := Real.sqrt_ne_zero'.2 hU0
    have w0 : √(-1 + c * t) ≠ 0 := Real.sqrt_ne_zero'.2 hW0
    have U0 : (1 + c * t) ^ p ≠ 0 := (Real.rpow_pos_of_pos hU0 p).ne'
    have W0 : (-1 + c * t) ^ p ≠ 0 := (Real.rpow_pos_of_pos hW0 p).ne'
    have U1 : 1 + c * t ≠ 0 := hU0.ne'
    have W1 : -1 + c * t ≠ 0 := hW0.ne'
    simp only [Pi.mul_apply]
    rw [e1, e2, eF2, eF1, half_pow hU0, half_pow hW0, l1 t ht, l2 t ht]
    field_simp
    ring_nf
    have pU : 0 < 1 + t * c := by linarith [mul_comm t c]
    have pW : 0 < -1 + t * c := by linarith [mul_comm t c]
    have pS : 0 < -1 + t ^ 2 * c ^ 2 := by nlinarith [mul_comm t c]
    have eU := inv_mul_cancel₀ pU.ne'
    have eW := inv_mul_cancel₀ pW.ne'
    have eS := inv_mul_cancel₀ pS.ne'
    linear_combination (t * (f * t) ^ m * d1 ^ p * c * (1 + t * c) ^ p * (-d2) ^ p * (-1 + t * c) ^
      p * p *
      (a + b * Real.arcosh (t * c)) ^ n) *
      ((-1 + t ^ 2 * c ^ 2)⁻¹ * (-1 + t * c) * eU + (-1 + t ^ 2 * c ^ 2)⁻¹ * (1 + t * c) * eW -
        ((1 + t * c)⁻¹ + (-1 + t * c)⁻¹) * eS)

/-- 7.2.4 #30, recurrence for `(f x)^m (a + b arcosh(c x))^n / √(d + e x²)` with an integer `m >
  1`. -/
theorem rubi724r30_holdsF_real : Rubi.Section7_2_4.rubi724r30.HoldsF .real := by
  have K := PowerCalc.real
  change AntiderivRecHoldsF Interp.real PowerExt.real "x" Rubi.Section7_2_4.rubi724r30.conditions
    Rubi.Section7_2_4.rubi724r30.body Rubi.Section7_2_4.rubi724r30.result
      Rubi.Section7_2_4.rubi724r30.integrals
  intro env hcs t hF
  simp [Rubi.Section7_2_4.rubi724r30, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f,
    env "m" = m, env "n" = n at *
  simp only [K.pow_neg_one, K.pow_two] at *
  simp only [pow_r, def_r, atd_r, lt_r, root_r, rootDef_r] at *
  obtain ⟨⟨hF0, hC, hA⟩, hR, hS⟩ := hF
  obtain ⟨hce, hn, -, hm⟩ := hcs
  change 0 < n at hn
  change 1 < m at hm
  have ht := one_lt_of_ev hC
  have hC' : ∀ᶠ x in 𝓝 t, 1 < c * x :=
    ((by fun_prop : Continuous fun x : ℝ => c * x).tendsto t).eventually (lt_mem_nhds ht)
  have he : e = -(c ^ 2 * d) := by linarith
  subst he
  have hQp : ∀ᶠ x in 𝓝 t, 0 < d + -(c ^ 2 * d) * x ^ 2 := hS.mono fun x h => by
    refine Real.sqrt_ne_zero'.1 ?_
    rcases h with h | h | h
    · exact h
    · exact h.ne'
    · exact h.1
  have hd : d < 0 := by
    have h0 := hQp.self_of_nhds
    by_contra h
    have h := not_lt.1 h
    nlinarith [mul_nonneg h (show (0 : ℝ) ≤ (c * t) ^ 2 - 1 by nlinarith)]
  have hc0 : c ≠ 0 := by
    rintro rfl
    rw [zero_mul] at ht
    linarith
  have hd0 : d ≠ 0 := hd.ne
  have hm0 : m ≠ 0 := by linarith
  have hfx0 : f * t ≠ 0 := by
    rcases hF0.self_of_nhds with h | h
    · exact h.ne'
    · exact h.1
  have hFj : ∀ j : ℤ, ∀ᶠ x in 𝓝 t, 0 < f * x ∨ f * x ≠ 0 ∧ ∃ k : ℤ, m + j = ↑k := fun j =>
    hF0.mono fun x h => h.imp_right fun h =>
      ⟨h.1, h.2.elim fun k hk => ⟨k + j, by push_cast; linarith⟩⟩
  have hF1 : ∀ᶠ x in 𝓝 t, 0 < f * x ∨ f * x ≠ 0 ∧ ∃ k : ℤ, m + -1 = ↑k := by
    simpa using hFj (-1)
  have hF2 : ∀ᶠ x in 𝓝 t, 0 < f * x ∨ f * x ≠ 0 ∧ ∃ k : ℤ, m + -2 = ↑k := by
    simpa using hFj (-2)
  have hA1 : ∀ᶠ x in 𝓝 t, 0 < a + b * Real.arcosh (c * x) ∨
      a + b * Real.arcosh (c * x) ≠ 0 ∧ ∃ k : ℤ, n + -1 = ↑k :=
    hA.mono fun x h => h.imp_right fun h =>
      ⟨h.1, h.2.elim fun k hk => ⟨k - 1, by push_cast; linarith⟩⟩
  have key : ∀ x, 1 < c * x →
      √(d + -(c ^ 2 * d) * x ^ 2) = √(-d) * (√(1 + c * x) * √(-1 + c * x)) := by
    intro x hx
    rw [show d + -(c ^ 2 * d) * x ^ 2 = -d * ((1 + c * x) * (-1 + c * x)) by ring,
      Real.sqrt_mul (by linarith), Real.sqrt_mul (by linarith)]
  have r1 : ∀ᶠ x in 𝓝 t, 0 ≤ 1 + c * x := hC'.mono fun x hx => by linarith
  have r2 : ∀ᶠ x in 𝓝 t, 0 ≤ -1 + c * x := hC'.mono fun x hx => by linarith
  refine ⟨?_, fun Φ i1 i2 => ⟨?_, ?_⟩⟩
  · repeat' apply And.intro
    all_goals assumption
  · repeat' apply And.intro
    all_goals first | assumption | (left; simp [hc0, hd0, hm0])
  have hQt := hQp.self_of_nhds
  have hA0 : a + b * Real.arcosh (c * t) ≠ 0 := by
    rcases hA.self_of_nhds with h | h
    · exact h.ne'
    · exact h.1
  have dQ : HasDerivAt (fun x => d + -(c ^ 2 * d) * x ^ 2) (-(c ^ 2 * d) * (2 * t)) t := by
    refine (((hasDerivAt_pow 2 t).const_mul (-(c ^ 2 * d))).const_add d).congr_deriv ?_
    push_cast
    ring
  have dF : HasDerivAt (fun x => f * x) f t := by simpa using (hasDerivAt_id t).const_mul f
  have dFm := dF.rpow_const (p := m + -1) (Or.inl hfx0)
  have dSq := dQ.sqrt hQt.ne'
  have dP := (((arcosh_d ht).const_mul b).const_add a).rpow_const (p := n) (Or.inl hA0)
  simp only [sub_eq_add_neg] at dFm dP
  have main := (((((dFm.const_mul f).mul dSq).mul dP).const_mul (-(c ^ 2 * d) * m)⁻¹).sub
    (i1.const_mul (b * f * n * (c * m)⁻¹ * (√(-d))⁻¹))).add
      (i2.const_mul (f ^ 2 * (m + -1) * (c ^ 2 * m)⁻¹))
  have hk : √(-d) ≠ 0 := Real.sqrt_ne_zero'.2 (by linarith)
  refine (main.congr_of_eventuallyEq ?_).congr_deriv ?_
  · filter_upwards [hC'] with x hx
    have u0 : √(1 + c * x) ≠ 0 := Real.sqrt_ne_zero'.2 (by linarith)
    have w0 : √(-1 + c * x) ≠ 0 := Real.sqrt_ne_zero'.2 (by linarith)
    simp only [Pi.mul_apply, Pi.add_apply, Pi.sub_apply]
    rw [key x hx]
    generalize √(1 + c * x) = u at u0 ⊢
    generalize √(-1 + c * x) = w at w0 ⊢
    field_simp
    ring
  · have hU0 : 0 < 1 + c * t := by linarith
    have hW0 : 0 < -1 + c * t := by linarith
    have u0 : √(1 + c * t) ≠ 0 := Real.sqrt_ne_zero'.2 hU0
    have w0 : √(-1 + c * t) ≠ 0 := Real.sqrt_ne_zero'.2 hW0
    have hu := Real.sq_sqrt hU0.le
    have hw := Real.sq_sqrt hW0.le
    have hk2 := Real.sq_sqrt (show (0 : ℝ) ≤ -d by linarith)
    have e1 : (f * t) ^ (m + -1) = (f * t) ^ (m + -2) * (f * t) := by
      rw [show m + -1 = m + -2 + 1 by ring, Real.rpow_add_one hfx0]
    have e0 : (f * t) ^ m = (f * t) ^ (m + -2) * (f * t) * (f * t) := by
      have h : m + -2 + 1 + 1 = m := by ring
      conv_lhs => rw [← h]
      rw [Real.rpow_add_one hfx0, Real.rpow_add_one hfx0]
    simp only [Pi.mul_apply]
    rw [show m + -1 + -1 = m + -2 by ring, e1, e0, key t ht]
    have hs : √(1 + c * t) ^ 2 * √(-1 + c * t) ^ 2 = c ^ 2 * t ^ 2 - 1 := by
      rw [hu, hw]
      ring
    field_simp
    linear_combination (-(f ^ 2 * (f * t) ^ (m + -2) * (t * c * b * n *
      (a + b * Real.arcosh (c * t)) ^ (n + -1) * √(1 + c * t) * √(-1 + c * t))) +
      f ^ 2 * (f * t) ^ (m + -2) * (a + b * Real.arcosh (c * t)) ^ n * (1 - m) *
        (√(1 + c * t) ^ 2 * √(-1 + c * t) ^ 2)) * hk2 -
      f ^ 2 * (f * t) ^ (m + -2) * (a + b * Real.arcosh (c * t)) ^ n * (1 - m) * d * hs

/-- 7.2.4 #31, recurrence for `(f x)^m (a + b arcosh(c x))^n / (√(d1 + e1 x) √(d2 + e2 x))` with an
  integer `m > 1`. -/
theorem rubi724r31_holdsF_real : Rubi.Section7_2_4.rubi724r31.HoldsF .real := by
  have K := PowerCalc.real
  change AntiderivRecHoldsF Interp.real PowerExt.real "x" Rubi.Section7_2_4.rubi724r31.conditions
    Rubi.Section7_2_4.rubi724r31.body Rubi.Section7_2_4.rubi724r31.result
      Rubi.Section7_2_4.rubi724r31.integrals
  intro env hcs t hF
  simp [Rubi.Section7_2_4.rubi724r31, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d1" = d1, env "d2" = d2, env "e1" = e1,
    env "e2" = e2, env "f" = f, env "m" = m, env "n" = n at *
  simp only [K.pow_neg_one, K.pow_two] at *
  simp only [pow_r, def_r, atd_r, lt_r, root_r, rootDef_r] at *
  obtain ⟨⟨hF0, hC, hA⟩, ⟨hR1, hR2⟩, hS⟩ := hF
  obtain ⟨he1, he2, hn, -, hm⟩ := hcs
  change 0 < n at hn
  change 1 < m at hm
  subst he1 he2
  have ht := one_lt_of_ev hC
  have hC' : ∀ᶠ x in 𝓝 t, 1 < c * x :=
    ((by fun_prop : Continuous fun x : ℝ => c * x).tendsto t).eventually (lt_mem_nhds ht)
  have hQp : ∀ᶠ x in 𝓝 t, 0 < d1 + c * d1 * x ∧ 0 < d2 + -(c * d2) * x := hS.mono fun x h => by
    have h' : √(d1 + c * d1 * x) * √(d2 + -(c * d2) * x) ≠ 0 := by
      rcases h with h | h | h
      · exact mul_ne_zero h.1 h.2
      · exact h.ne'
      · exact h.1
    exact ⟨Real.sqrt_ne_zero'.1 (left_ne_zero_of_mul h'),
      Real.sqrt_ne_zero'.1 (right_ne_zero_of_mul h')⟩
  have hd1 : 0 < d1 := by
    have h0 := hQp.self_of_nhds.1
    rw [show d1 + c * d1 * t = d1 * (1 + c * t) by ring] at h0
    exact pos_of_mul_pos_left h0 (by linarith)
  have hd2 : 0 < -d2 := by
    have h0 := hQp.self_of_nhds.2
    rw [show d2 + -(c * d2) * t = -d2 * (-1 + c * t) by ring] at h0
    exact pos_of_mul_pos_left h0 (by linarith)
  have hd2' : d2 ≠ 0 := by linarith
  have hc0 : c ≠ 0 := by
    rintro rfl
    rw [zero_mul] at ht
    linarith
  have hm0 : m ≠ 0 := by linarith
  have key1 : ∀ x, 1 < c * x → √(d1 + c * d1 * x) = √d1 * √(1 + c * x) := by
    intro x hx
    rw [show d1 + c * d1 * x = d1 * (1 + c * x) by ring, Real.sqrt_mul hd1.le]
  have key2 : ∀ x, 1 < c * x → √(d2 + -(c * d2) * x) = √(-d2) * √(-1 + c * x) := by
    intro x hx
    rw [show d2 + -(c * d2) * x = -d2 * (-1 + c * x) by ring, Real.sqrt_mul hd2.le]
  have hfx0 : f * t ≠ 0 := by
    rcases hF0.self_of_nhds with h | h
    · exact h.ne'
    · exact h.1
  have hFj : ∀ j : ℤ, ∀ᶠ x in 𝓝 t, 0 < f * x ∨ f * x ≠ 0 ∧ ∃ k : ℤ, m + j = ↑k := fun j =>
    hF0.mono fun x h => h.imp_right fun h =>
      ⟨h.1, h.2.elim fun k hk => ⟨k + j, by push_cast; linarith⟩⟩
  have hF1 : ∀ᶠ x in 𝓝 t, 0 < f * x ∨ f * x ≠ 0 ∧ ∃ k : ℤ, m + -1 = ↑k := by
    simpa using hFj (-1)
  have hF2 : ∀ᶠ x in 𝓝 t, 0 < f * x ∨ f * x ≠ 0 ∧ ∃ k : ℤ, m + -2 = ↑k := by
    simpa using hFj (-2)
  have hA1 : ∀ᶠ x in 𝓝 t, 0 < a + b * Real.arcosh (c * x) ∨
      a + b * Real.arcosh (c * x) ≠ 0 ∧ ∃ k : ℤ, n + -1 = ↑k :=
    hA.mono fun x h => h.imp_right fun h =>
      ⟨h.1, h.2.elim fun k hk => ⟨k - 1, by push_cast; linarith⟩⟩
  have r1 : ∀ᶠ x in 𝓝 t, 0 ≤ 1 + c * x := hC'.mono fun x hx => by linarith
  have r2 : ∀ᶠ x in 𝓝 t, 0 ≤ -1 + c * x := hC'.mono fun x hx => by linarith
  have hs1 : ∀ᶠ x in 𝓝 t, ¬√(d1 + c * d1 * x) = 0 ∨ 0 < √(d1 + c * d1 * x) ∨
      √(d1 + c * d1 * x) ≠ 0 ∧ ∃ k : ℤ, (-1 : ℝ) = ↑k :=
    hQp.mono fun x h => Or.inl (Real.sqrt_pos.2 h.1).ne'
  have hs2 : ∀ᶠ x in 𝓝 t, ¬√(d2 + -(c * d2) * x) = 0 ∨ 0 < √(d2 + -(c * d2) * x) ∨
      √(d2 + -(c * d2) * x) ≠ 0 ∧ ∃ k : ℤ, (-1 : ℝ) = ↑k :=
    hQp.mono fun x h => Or.inl (Real.sqrt_pos.2 h.2).ne'
  refine ⟨?_, fun Φ i1 i2 => ⟨?_, ?_⟩⟩
  · repeat' apply And.intro
    all_goals assumption
  · repeat' apply And.intro
    all_goals first | assumption | (left; simp [hc0, hd1.ne', hd2', hm0])
  have q1 := hQp.self_of_nhds.1
  have q2 := hQp.self_of_nhds.2
  have hA0 : a + b * Real.arcosh (c * t) ≠ 0 := by
    rcases hA.self_of_nhds with h | h
    · exact h.ne'
    · exact h.1
  have dQ1 : HasDerivAt (fun x => d1 + c * d1 * x) (c * d1) t := by
    simpa using ((hasDerivAt_id t).const_mul (c * d1)).const_add d1
  have dQ2 : HasDerivAt (fun x => d2 + -(c * d2) * x) (-(c * d2)) t := by
    simpa using ((hasDerivAt_id t).const_mul (-(c * d2))).const_add d2
  have dF : HasDerivAt (fun x => f * x) f t := by simpa using (hasDerivAt_id t).const_mul f
  have dFm := dF.rpow_const (p := m + -1) (Or.inl hfx0)
  have dP := (((arcosh_d ht).const_mul b).const_add a).rpow_const (p := n) (Or.inl hA0)
  simp only [sub_eq_add_neg] at dFm dP
  have main := ((((((dFm.const_mul f).mul (dQ1.sqrt q1.ne')).mul (dQ2.sqrt q2.ne')).mul
    dP).const_mul
    (c * d1 * -(c * d2) * m)⁻¹).sub
    (i1.const_mul (b * f * n * (c * m)⁻¹ * ((√d1)⁻¹ * (√(-d2))⁻¹)))).add
      (i2.const_mul (f ^ 2 * (m + -1) * (c ^ 2 * m)⁻¹))
  have k1 : √d1 ≠ 0 := Real.sqrt_ne_zero'.2 hd1
  have k2 : √(-d2) ≠ 0 := Real.sqrt_ne_zero'.2 hd2
  refine (main.congr_of_eventuallyEq ?_).congr_deriv ?_
  · filter_upwards [hC'] with x hx
    have u0 : √(1 + c * x) ≠ 0 := Real.sqrt_ne_zero'.2 (by linarith)
    have w0 : √(-1 + c * x) ≠ 0 := Real.sqrt_ne_zero'.2 (by linarith)
    simp only [Pi.mul_apply, Pi.add_apply, Pi.sub_apply]
    rw [key1 x hx, key2 x hx]
    generalize √(1 + c * x) = u at u0 ⊢
    generalize √(-1 + c * x) = w at w0 ⊢
    field_simp
    ring
  · have hU0 : 0 < 1 + c * t := by linarith
    have hW0 : 0 < -1 + c * t := by linarith
    have u0 : √(1 + c * t) ≠ 0 := Real.sqrt_ne_zero'.2 hU0
    have w0 : √(-1 + c * t) ≠ 0 := Real.sqrt_ne_zero'.2 hW0
    have hu := Real.sq_sqrt hU0.le
    have hw := Real.sq_sqrt hW0.le
    have hk1 := Real.sq_sqrt hd1.le
    have hk2 := Real.sq_sqrt hd2.le
    have e1 : (f * t) ^ (m + -1) = (f * t) ^ (m + -2) * (f * t) := by
      rw [show m + -1 = m + -2 + 1 by ring, Real.rpow_add_one hfx0]
    have e0 : (f * t) ^ m = (f * t) ^ (m + -2) * (f * t) * (f * t) := by
      have h : m + -2 + 1 + 1 = m := by ring
      conv_lhs => rw [← h]
      rw [Real.rpow_add_one hfx0, Real.rpow_add_one hfx0]
    simp only [Pi.mul_apply]
    rw [show m + -1 + -1 = m + -2 by ring, e1, e0, key1 t ht, key2 t ht]
    field_simp
    have hu' : √(1 + t * c) ^ 2 = 1 + t * c := by rw [mul_comm t c]; exact hu
    have hw' : √(-1 + t * c) ^ 2 = -1 + t * c := by rw [mul_comm t c]; exact hw
    ring_nf
    simp only [hu', hw', hk1, hk2]
    ring_nf

/-- 7.2.4 #20, recurrence for `(f x)^m (d + e x²)^p (a + b arcosh(c x))^n` with `p < -1` and an
  integer `m > 1`. -/
theorem rubi724r20_holdsF_real : Rubi.Section7_2_4.rubi724r20.HoldsF .real := by
  have K := PowerCalc.real
  change AntiderivRecHoldsF Interp.real PowerExt.real "x" Rubi.Section7_2_4.rubi724r20.conditions
    Rubi.Section7_2_4.rubi724r20.body Rubi.Section7_2_4.rubi724r20.result
      Rubi.Section7_2_4.rubi724r20.integrals
  intro env hcs t hF
  simp [Rubi.Section7_2_4.rubi724r20, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f,
    env "m" = m, env "n" = n, env "p" = p at *
  simp only [K.pow_neg_one, K.pow_two] at *
  simp only [pow_r, def_r, atd_r, lt_r] at *
  obtain ⟨⟨hF0, hQ⟩, hC, hA⟩ := hF
  obtain ⟨hce, hn, hp, -, hm⟩ := hcs
  change 0 < n at hn
  change p < -1 at hp
  change 1 < m at hm
  have hfx0 : f * t ≠ 0 := by
    rcases hF0.self_of_nhds with h | h
    · exact h.ne'
    · exact h.1
  have hFj : ∀ j : ℤ, ∀ᶠ x in 𝓝 t, 0 < f * x ∨ f * x ≠ 0 ∧ ∃ k : ℤ, m + j = ↑k := fun j =>
    hF0.mono fun x h => h.imp_right fun h =>
      ⟨h.1, h.2.elim fun k hk => ⟨k + j, by push_cast; linarith⟩⟩
  have hF1 : ∀ᶠ x in 𝓝 t, 0 < f * x ∨ f * x ≠ 0 ∧ ∃ k : ℤ, m + -1 = ↑k := by
    simpa using hFj (-1)
  have hF2 : ∀ᶠ x in 𝓝 t, 0 < f * x ∨ f * x ≠ 0 ∧ ∃ k : ℤ, m + -2 = ↑k := by
    simpa using hFj (-2)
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
  have hc0 : c ≠ 0 := by
    rintro rfl
    rw [zero_mul] at ht
    linarith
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
    all_goals first | assumption | exact hUq _ | exact hWq _ | (left; simp [hd0, hp1, hc0])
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
  have dF : HasDerivAt (fun x => f * x) f t := by simpa using (hasDerivAt_id t).const_mul f
  have dFm := dF.rpow_const (p := m + -1) (Or.inl hfx0)
  have dQp := dQ.rpow_const (p := p + 1) (Or.inl hQ0)
  have dP := (((arcosh_d ht).const_mul b).const_add a).rpow_const (p := n) (Or.inl hA0)
  simp only [sub_eq_add_neg, add_neg_cancel_right] at dFm dQp dP
  have main := (((((dFm.const_mul f).mul dQp).mul dP).const_mul (2 * -(c ^ 2 * d) * (p + 1))⁻¹).sub
    (i1.const_mul (f ^ 2 * (m + -1) * (2 * -(c ^ 2 * d) * (p + 1))⁻¹))).sub
      (i2.const_mul (b * f * n * (2 * c * (p + 1))⁻¹ * (-d) ^ p))
  refine (main.congr_of_eventuallyEq ?_).congr_deriv ?_
  · filter_upwards [hC'] with x hx
    have u0 : (1 + c * x) ^ p ≠ 0 := (Real.rpow_pos_of_pos (by linarith) p).ne'
    have w0 : (-1 + c * x) ^ p ≠ 0 := (Real.rpow_pos_of_pos (by linarith) p).ne'
    simp only [Pi.mul_apply, Pi.sub_apply]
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
    have e1 : (f * t) ^ (m + -1) = (f * t) ^ (m + -2) * (f * t) := by
      rw [show m + -1 = m + -2 + 1 by ring, Real.rpow_add_one hfx0]
    have e0 : (f * t) ^ m = (f * t) ^ (m + -2) * (f * t) * (f * t) := by
      have h : m + -2 + 1 + 1 = m := by ring
      conv_lhs => rw [← h]
      rw [Real.rpow_add_one hfx0, Real.rpow_add_one hfx0]
    simp only [Pi.mul_apply]
    rw [show m + -1 + -1 = m + -2 by ring, e1, e0, Real.rpow_add_one hQ0, half_pow' hU0,
      half_pow' hW0, qsplit ht hdk]
    have hu' : √(1 + t * c) ^ 2 = 1 + t * c := by rw [mul_comm t c]; exact hu
    have hw' : √(-1 + t * c) ^ 2 = -1 + t * c := by rw [mul_comm t c]; exact hw
    field_simp
    ring_nf
    simp only [hu', hw']
    ring_nf

/-- 7.2.4 #21, recurrence for `(f x)^m (d1 + e1 x)^p (d2 + e2 x)^p (a + b arcosh(c x))^n` with `p <
  -1`, integer `m > 1`. -/
theorem rubi724r21_holdsF_real : Rubi.Section7_2_4.rubi724r21.HoldsF .real := by
  have K := PowerCalc.real
  change AntiderivRecHoldsF Interp.real PowerExt.real "x" Rubi.Section7_2_4.rubi724r21.conditions
    Rubi.Section7_2_4.rubi724r21.body Rubi.Section7_2_4.rubi724r21.result
      Rubi.Section7_2_4.rubi724r21.integrals
  intro env hcs t hF
  simp [Rubi.Section7_2_4.rubi724r21, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d1" = d1, env "d2" = d2, env "e1" = e1,
    env "e2" = e2, env "f" = f, env "m" = m, env "n" = n, env "p" = p at *
  simp only [K.pow_neg_one, K.pow_two] at *
  simp only [pow_r, def_r, atd_r, lt_r] at *
  obtain ⟨⟨⟨hF0, hQ1⟩, hQ2⟩, hC, hA⟩ := hF
  obtain ⟨he1, he2, hn, hp, -, hm⟩ := hcs
  change 0 < n at hn
  change p < -1 at hp
  change 1 < m at hm
  have hfx0 : f * t ≠ 0 := by
    rcases hF0.self_of_nhds with h | h
    · exact h.ne'
    · exact h.1
  have hFj : ∀ j : ℤ, ∀ᶠ x in 𝓝 t, 0 < f * x ∨ f * x ≠ 0 ∧ ∃ k : ℤ, m + j = ↑k := fun j =>
    hF0.mono fun x h => h.imp_right fun h =>
      ⟨h.1, h.2.elim fun k hk => ⟨k + j, by push_cast; linarith⟩⟩
  have hF1 : ∀ᶠ x in 𝓝 t, 0 < f * x ∨ f * x ≠ 0 ∧ ∃ k : ℤ, m + -1 = ↑k := by
    simpa using hFj (-1)
  have hF2 : ∀ᶠ x in 𝓝 t, 0 < f * x ∨ f * x ≠ 0 ∧ ∃ k : ℤ, m + -2 = ↑k := by
    simpa using hFj (-2)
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
  have hc0 : c ≠ 0 := by
    rintro rfl
    rw [zero_mul] at ht
    linarith
  refine ⟨?_, fun Φ i1 i2 => ⟨?_, ?_⟩⟩
  · repeat' apply And.intro
    all_goals first | assumption | exact hUq _ | exact hWq _
  · repeat' apply And.intro
    all_goals first | assumption | exact hUq _ | exact hWq _ | (left; simp [hd1, hd2', hp1, hc0])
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
  have dF : HasDerivAt (fun x => f * x) f t := by simpa using (hasDerivAt_id t).const_mul f
  have dFm := dF.rpow_const (p := m + -1) (Or.inl hfx0)
  have dP1 := dQ1.rpow_const (p := p + 1) (Or.inl q1)
  have dP2 := dQ2.rpow_const (p := p + 1) (Or.inl q2)
  have dP := (((arcosh_d ht).const_mul b).const_add a).rpow_const (p := n) (Or.inl hA0)
  simp only [sub_eq_add_neg, add_neg_cancel_right] at dFm dP1 dP2 dP
  have main := ((((((dFm.const_mul f).mul dP1).mul dP2).mul dP).const_mul
    (2 * (c * d1) * -(c * d2) * (p + 1))⁻¹).sub
    (i1.const_mul (f ^ 2 * (m + -1) * (2 * (c * d1) * -(c * d2) * (p + 1))⁻¹))).sub
      (i2.const_mul (b * f * n * (2 * c * (p + 1))⁻¹ * (d1 ^ p * (-d2) ^ p)))
  refine (main.congr_of_eventuallyEq ?_).congr_deriv ?_
  · filter_upwards [hC'] with x hx
    have u0 : (1 + c * x) ^ p ≠ 0 := (Real.rpow_pos_of_pos (by linarith) p).ne'
    have w0 : (-1 + c * x) ^ p ≠ 0 := (Real.rpow_pos_of_pos (by linarith) p).ne'
    simp only [Pi.mul_apply, Pi.sub_apply]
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
    have hu' : √(1 + t * c) ^ 2 = 1 + t * c := by rw [mul_comm t c]; exact hu
    have hw' : √(-1 + t * c) ^ 2 = -1 + t * c := by rw [mul_comm t c]; exact hw
    have e1 : (f * t) ^ (m + -1) = (f * t) ^ (m + -2) * (f * t) := by
      rw [show m + -1 = m + -2 + 1 by ring, Real.rpow_add_one hfx0]
    have e0 : (f * t) ^ m = (f * t) ^ (m + -2) * (f * t) * (f * t) := by
      have h : m + -2 + 1 + 1 = m := by ring
      conv_lhs => rw [← h]
      rw [Real.rpow_add_one hfx0, Real.rpow_add_one hfx0]
    simp only [Pi.mul_apply]
    rw [show m + -1 + -1 = m + -2 by ring, e1, e0, Real.rpow_add_one q1, Real.rpow_add_one q2,
      half_pow' hU0, half_pow' hW0, l1 t ht, l2 t ht, f1, f2]
    field_simp
    ring_nf
    simp only [hu', hw']
    ring_nf

/-- 7.2.4 #11, recurrence for `(f x)^m √(d1 + e1 x) √(d2 + e2 x) (a + b arcosh(c x))^n` with `m <
  -1`. -/
theorem rubi724r11_holdsF_real : Rubi.Section7_2_4.rubi724r11.HoldsF .real := by
  have K := PowerCalc.real
  change AntiderivRecHoldsF Interp.real PowerExt.real "x" Rubi.Section7_2_4.rubi724r11.conditions
    Rubi.Section7_2_4.rubi724r11.body Rubi.Section7_2_4.rubi724r11.result
      Rubi.Section7_2_4.rubi724r11.integrals
  intro env hcs t hF
  simp [Rubi.Section7_2_4.rubi724r11, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d1" = d1, env "d2" = d2,
    env "e1" = e1, env "e2" = e2,
    env "f" = f, env "m" = m, env "n" = n at *
  simp only [K.pow_neg_one, K.pow_two] at *
  simp only [pow_r, def_r, atd_r, lt_r, root_r, rootDef_r] at *
  obtain ⟨⟨⟨hF0, hR1⟩, hR2⟩, hC, hA⟩ := hF
  obtain ⟨he1, he2, hn, hm⟩ := hcs
  change m < -1 at hm
  have hfx0 : f * t ≠ 0 := by
    rcases hF0.self_of_nhds with h | h
    · exact h.ne'
    · exact h.1
  have hf0 : f ≠ 0 := left_ne_zero_of_mul hfx0
  have hm1 : m + 1 ≠ 0 := by linarith
  have hFj : ∀ j : ℤ, ∀ᶠ x in 𝓝 t, 0 < f * x ∨ f * x ≠ 0 ∧ ∃ k : ℤ, m + j = ↑k := fun j =>
    hF0.mono fun x h => h.imp_right fun h =>
      ⟨h.1, h.2.elim fun k hk => ⟨k + j, by push_cast; linarith⟩⟩
  have hF1 : ∀ᶠ x in 𝓝 t, 0 < f * x ∨ f * x ≠ 0 ∧ ∃ k : ℤ, m + 1 = ↑k := by
    simpa using hFj 1
  have hF2 : ∀ᶠ x in 𝓝 t, 0 < f * x ∨ f * x ≠ 0 ∧ ∃ k : ℤ, m + 2 = ↑k := by
    simpa using hFj 2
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
    all_goals first | assumption | (left; simp [hf0, hm1])
  have hA0 : a + b * Real.arcosh (c * t) ≠ 0 := by
    rcases hA.self_of_nhds with h | h
    · exact h.ne'
    · exact h.1
  have dF : HasDerivAt (fun x => f * x) f t := by simpa using (hasDerivAt_id t).const_mul f
  have dFm := dF.rpow_const (p := m + 1) (Or.inl hfx0)
  have dP := (((arcosh_d ht).const_mul b).const_add a).rpow_const (p := n) (Or.inl hA0)
  simp only [sub_eq_add_neg, add_neg_cancel_right] at dFm dP
  have main := ((((dFm.mul (s_d ht)).mul dP).const_mul ((f * (m + 1))⁻¹ * (√d1 * √(-d2)))).sub
    (i1.const_mul (b * c * n * (f * (m + 1))⁻¹ * (√d1 * √(-d2))))).sub
      (i2.const_mul (c ^ 2 * (f ^ 2 * (m + 1))⁻¹ * (√d1 * √(-d2))))
  refine (main.congr_of_eventuallyEq ?_).congr_deriv ?_
  · filter_upwards [hC'] with x hx
    have u0 : √(1 + c * x) ≠ 0 := Real.sqrt_ne_zero'.2 (by linarith)
    have w0 : √(-1 + c * x) ≠ 0 := Real.sqrt_ne_zero'.2 (by linarith)
    simp only [key1 x hx, key2 x hx, Pi.mul_apply, Pi.sub_apply]
    generalize √(1 + c * x) = u at u0 ⊢
    generalize √(-1 + c * x) = w at w0 ⊢
    field_simp
    ring
  · rw [key1 t ht, key2 t ht]
    have u0 : √(1 + c * t) ≠ 0 := Real.sqrt_ne_zero'.2 (by linarith)
    have w0 : √(-1 + c * t) ≠ 0 := Real.sqrt_ne_zero'.2 (by linarith)
    have hu := Real.sq_sqrt (show (0 : ℝ) ≤ 1 + c * t by linarith)
    have hw := Real.sq_sqrt (show (0 : ℝ) ≤ -1 + c * t by linarith)
    have hu' : √(1 + t * c) ^ 2 = 1 + t * c := by rw [mul_comm t c]; exact hu
    have hw' : √(-1 + t * c) ^ 2 = -1 + t * c := by rw [mul_comm t c]; exact hw
    have eF1 : (f * t) ^ (m + 1) = (f * t) ^ m * (f * t) := Real.rpow_add_one hfx0 m
    have eF2 : (f * t) ^ (m + 2) = (f * t) ^ m * (f * t) * (f * t) := by
      rw [show m + 2 = m + 1 + 1 by ring, Real.rpow_add_one hfx0, eF1]
    simp only [Pi.mul_apply]
    rw [eF2, eF1]
    have u0' : √(1 + t * c) ≠ 0 := by rw [mul_comm t c]; exact u0
    have w0' : √(-1 + t * c) ≠ 0 := by rw [mul_comm t c]; exact w0
    field_simp
    ring_nf

/-- 7.2.4 #23, recurrence for `(f x)^m (d1 + e1 x)^p (d2 + e2 x)^p (a + b arcosh(c x))^n` with `p <
  -1`, `m ≤ 1`. -/
theorem rubi724r23_holdsF_real : Rubi.Section7_2_4.rubi724r23.HoldsF .real := by
  have K := PowerCalc.real
  change AntiderivRecHoldsF Interp.real PowerExt.real "x" Rubi.Section7_2_4.rubi724r23.conditions
    Rubi.Section7_2_4.rubi724r23.body Rubi.Section7_2_4.rubi724r23.result
      Rubi.Section7_2_4.rubi724r23.integrals
  intro env hcs t hF
  simp [Rubi.Section7_2_4.rubi724r23, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d1" = d1, env "d2" = d2, env "e1" = e1,
    env "e2" = e2, env "f" = f, env "m" = m, env "n" = n, env "p" = p at *
  simp only [K.pow_neg_one] at *
  simp only [pow_r, def_r, atd_r, lt_r] at *
  obtain ⟨⟨⟨hF0, hQ1⟩, hQ2⟩, hC, hA⟩ := hF
  obtain ⟨he1, he2, hn, hp, -, -⟩ := hcs
  change 0 < n at hn
  change p < -1 at hp
  have hfx0 : f * t ≠ 0 := by
    rcases hF0.self_of_nhds with h | h
    · exact h.ne'
    · exact h.1
  have hFj : ∀ j : ℤ, ∀ᶠ x in 𝓝 t, 0 < f * x ∨ f * x ≠ 0 ∧ ∃ k : ℤ, m + j = ↑k := fun j =>
    hF0.mono fun x h => h.imp_right fun h =>
      ⟨h.1, h.2.elim fun k hk => ⟨k + j, by push_cast; linarith⟩⟩
  have hf0 : f ≠ 0 := left_ne_zero_of_mul hfx0
  have hF1 : ∀ᶠ x in 𝓝 t, 0 < f * x ∨ f * x ≠ 0 ∧ ∃ k : ℤ, m + 1 = ↑k := by
    simpa using hFj 1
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
  have hc0 : c ≠ 0 := by
    rintro rfl
    rw [zero_mul] at ht
    linarith
  refine ⟨?_, fun Φ i1 i2 => ⟨?_, ?_⟩⟩
  · repeat' apply And.intro
    all_goals first | assumption | exact hUq _ | exact hWq _
  · repeat' apply And.intro
    all_goals first | assumption | exact hUq _ | exact hWq _ | (left; simp [hd1, hd2', hp1, hf0])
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
  have dF : HasDerivAt (fun x => f * x) f t := by simpa using (hasDerivAt_id t).const_mul f
  have dFm := dF.rpow_const (p := m + 1) (Or.inl hfx0)
  have dP1 := dQ1.rpow_const (p := p + 1) (Or.inl q1)
  have dP2 := dQ2.rpow_const (p := p + 1) (Or.inl q2)
  have dP := (((arcosh_d ht).const_mul b).const_add a).rpow_const (p := n) (Or.inl hA0)
  simp only [sub_eq_add_neg, add_neg_cancel_right] at dFm dP1 dP2 dP
  have main := (((((dFm.mul dP1).mul dP2).mul dP).const_mul
    (-(2 * d1 * d2 * f * (p + 1))⁻¹)).add
    (i1.const_mul ((m + 2 * p + 3) * (2 * d1 * d2 * (p + 1))⁻¹))).sub
      (i2.const_mul (b * c * n * (2 * f * (p + 1))⁻¹ * (d1 ^ p * (-d2) ^ p)))
  refine (main.congr_of_eventuallyEq ?_).congr_deriv ?_
  · filter_upwards [hC'] with x hx
    have u0 : (1 + c * x) ^ p ≠ 0 := (Real.rpow_pos_of_pos (by linarith) p).ne'
    have w0 : (-1 + c * x) ^ p ≠ 0 := (Real.rpow_pos_of_pos (by linarith) p).ne'
    simp only [Pi.mul_apply, Pi.sub_apply, Pi.add_apply]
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
    have hu' : √(1 + t * c) ^ 2 = 1 + t * c := by rw [mul_comm t c]; exact hu
    have hw' : √(-1 + t * c) ^ 2 = -1 + t * c := by rw [mul_comm t c]; exact hw
    have eF1 : (f * t) ^ (m + 1) = (f * t) ^ m * (f * t) := Real.rpow_add_one hfx0 m
    simp only [Pi.mul_apply]
    rw [eF1, Real.rpow_add_one q1, Real.rpow_add_one q2,
      half_pow' hU0, half_pow' hW0, l1 t ht, l2 t ht, f1, f2]
    have inv : (√(1 + c * t) * √(-1 + c * t))⁻¹ =
        √(1 + c * t) * √(-1 + c * t) * ((1 + c * t) * (-1 + c * t))⁻¹ := by
      field_simp
      rw [hu, hw]
    rw [inv]
    field_simp
    ring_nf
    have hq : -1 + t ^ 2 * c ^ 2 ≠ 0 := by nlinarith
    linear_combination t * (f * t) ^ m * d1 ^ p * c * (1 + t * c) ^ p * (-d2) ^ p *
      (-1 + t * c) ^ p * b * √(1 + t * c) * √(-1 + t * c) * n *
        (a + b * Real.arcosh (t * c)) ^ (-1 + n) * mul_inv_cancel₀ hq

/-- 7.2.4 #7, recurrence for `(f x)^m (d1 + e1 x)^p (d2 + e2 x)^p (a + b arcosh(c x))^n` with `m +
  2p + 3 = 0`. -/
theorem rubi724r7_holdsF_real : Rubi.Section7_2_4.rubi724r7.HoldsF .real := by
  have K := PowerCalc.real
  change AntiderivRecHoldsF Interp.real PowerExt.real "x" Rubi.Section7_2_4.rubi724r7.conditions
    Rubi.Section7_2_4.rubi724r7.body Rubi.Section7_2_4.rubi724r7.result
      Rubi.Section7_2_4.rubi724r7.integrals
  intro env hcs t hF
  simp [Rubi.Section7_2_4.rubi724r7, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d1" = d1, env "d2" = d2, env "e1" = e1,
    env "e2" = e2, env "f" = f, env "m" = m, env "n" = n, env "p" = p at *
  simp only [K.pow_neg_one] at *
  simp only [pow_r, def_r, atd_r, lt_r] at *
  obtain ⟨⟨⟨hF0, hQ1⟩, hQ2⟩, hC, hA⟩ := hF
  obtain ⟨he1, he2, hn, hm, hpn⟩ := hcs
  change 0 < n at hn
  have hm1 : m + 1 ≠ 0 := fun h => hpn (by linarith)
  have hfx0 : f * t ≠ 0 := by
    rcases hF0.self_of_nhds with h | h
    · exact h.ne'
    · exact h.1
  have hFj : ∀ j : ℤ, ∀ᶠ x in 𝓝 t, 0 < f * x ∨ f * x ≠ 0 ∧ ∃ k : ℤ, m + j = ↑k := fun j =>
    hF0.mono fun x h => h.imp_right fun h =>
      ⟨h.1, h.2.elim fun k hk => ⟨k + j, by push_cast; linarith⟩⟩
  have hf0 : f ≠ 0 := left_ne_zero_of_mul hfx0
  have hF1 : ∀ᶠ x in 𝓝 t, 0 < f * x ∨ f * x ≠ 0 ∧ ∃ k : ℤ, m + 1 = ↑k := by
    simpa using hFj 1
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
  have hp1 : p + 1 ≠ 0 := fun h => hpn (by linarith)
  have hd1 : d1 ≠ 0 := by
    rintro rfl
    simp at q1
  have hd2' : d2 ≠ 0 := by
    rintro rfl
    simp at q2
  have hc0 : c ≠ 0 := by
    rintro rfl
    rw [zero_mul] at ht
    linarith
  refine ⟨?_, fun Φ i1 => ⟨?_, ?_⟩⟩
  · repeat' apply And.intro
    all_goals first | assumption | exact hUq _ | exact hWq _
  · repeat' apply And.intro
    all_goals first | assumption | exact hUq _ | exact hWq _ | (left; simp [hd1, hd2', hf0, hm1])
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
  have dF : HasDerivAt (fun x => f * x) f t := by simpa using (hasDerivAt_id t).const_mul f
  have dFm := dF.rpow_const (p := m + 1) (Or.inl hfx0)
  have dP1 := dQ1.rpow_const (p := p + 1) (Or.inl q1)
  have dP2 := dQ2.rpow_const (p := p + 1) (Or.inl q2)
  have dP := (((arcosh_d ht).const_mul b).const_add a).rpow_const (p := n) (Or.inl hA0)
  simp only [sub_eq_add_neg, add_neg_cancel_right] at dFm dP1 dP2 dP
  have main := ((((dFm.mul dP1).mul dP2).mul dP).const_mul (d1 * d2 * f * (m + 1))⁻¹).add
    (i1.const_mul (b * c * n * (f * (m + 1))⁻¹ * (d1 ^ p * (-d2) ^ p)))
  refine (main.congr_of_eventuallyEq ?_).congr_deriv ?_
  · filter_upwards [hC'] with x hx
    have u0 : (1 + c * x) ^ p ≠ 0 := (Real.rpow_pos_of_pos (by linarith) p).ne'
    have w0 : (-1 + c * x) ^ p ≠ 0 := (Real.rpow_pos_of_pos (by linarith) p).ne'
    simp only [Pi.mul_apply, Pi.add_apply]
    rw [l1 x hx, l2 x hx]
    generalize (1 + c * x) ^ p = u at u0 ⊢
    generalize (-1 + c * x) ^ p = w at w0 ⊢
    field_simp
  · have hd2 : -d2 ≠ 0 := neg_ne_zero.2 hd2'
    have u0 : √(1 + c * t) ≠ 0 := Real.sqrt_ne_zero'.2 hU0
    have w0 : √(-1 + c * t) ≠ 0 := Real.sqrt_ne_zero'.2 hW0
    have U0 : (1 + c * t) ^ p ≠ 0 := (Real.rpow_pos_of_pos hU0 p).ne'
    have W0 : (-1 + c * t) ^ p ≠ 0 := (Real.rpow_pos_of_pos hW0 p).ne'
    have U1 : 1 + c * t ≠ 0 := hU0.ne'
    have W1 : -1 + c * t ≠ 0 := hW0.ne'
    have hu := Real.sq_sqrt hU0.le
    have hw := Real.sq_sqrt hW0.le
    have hu' : √(1 + t * c) ^ 2 = 1 + t * c := by rw [mul_comm t c]; exact hu
    have hw' : √(-1 + t * c) ^ 2 = -1 + t * c := by rw [mul_comm t c]; exact hw
    have eF1 : (f * t) ^ (m + 1) = (f * t) ^ m * (f * t) := Real.rpow_add_one hfx0 m
    simp only [Pi.mul_apply]
    rw [eF1, Real.rpow_add_one q1, Real.rpow_add_one q2,
      half_pow' hU0, half_pow' hW0, l1 t ht, l2 t ht, f1, f2]
    have inv : (√(1 + c * t) * √(-1 + c * t))⁻¹ =
        √(1 + c * t) * √(-1 + c * t) * ((1 + c * t) * (-1 + c * t))⁻¹ := by
      field_simp
      rw [hu, hw]
    rw [inv]
    field_simp
    ring_nf
    have hq : -1 + t ^ 2 * c ^ 2 ≠ 0 := by nlinarith
    linear_combination -(t * (f * t) ^ m * d1 ^ p * c * (1 + t * c) ^ p * (-d2) ^ p *
      (-1 + t * c) ^ p * b * √(1 + t * c) * √(-1 + t * c) * n *
        (a + b * Real.arcosh (t * c)) ^ (-1 + n)) * mul_inv_cancel₀ hq -
      t ^ 2 * (f * t) ^ m * d1 ^ p * c ^ 2 * (1 + t * c) ^ p * (-d2) ^ p * (-1 + t * c) ^ p *
        (a + b * Real.arcosh (t * c)) ^ n * hm

/-- 7.2.4 #9, recurrence for `(f x)^m (d + e x²)^p (a + b arcosh(c x))` with an integer `p > 0` and
  odd `m < -1`. -/
theorem rubi724r9_holdsF_real : Rubi.Section7_2_4.rubi724r9.HoldsF .real := by
  have K := PowerCalc.real
  change AntiderivRecHoldsF Interp.real PowerExt.real "x" Rubi.Section7_2_4.rubi724r9.conditions
    Rubi.Section7_2_4.rubi724r9.body Rubi.Section7_2_4.rubi724r9.result
      Rubi.Section7_2_4.rubi724r9.integrals
  intro env hcs t hF
  simp [Rubi.Section7_2_4.rubi724r9, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f,
    env "m" = m, env "p" = p at *
  simp only [K.pow_neg_one, K.pow_two] at *
  simp only [pow_r, def_r, atd_r, lt_r] at *
  obtain ⟨⟨hF0, hQ⟩, hC⟩ := hF
  obtain ⟨hce, ⟨pk, hpk⟩, hp, -, hm⟩ := hcs
  have hpi : p = pk := (Interp.real.toInt?_eq _ _).1 hpk
  change 0 < p at hp
  change (m + 1) * 2⁻¹ < 0 at hm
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
  have ht := one_lt_of_ev hC
  have hC' : ∀ᶠ x in 𝓝 t, 1 < c * x :=
    ((by fun_prop : Continuous fun x : ℝ => c * x).tendsto t).eventually (lt_mem_nhds ht)
  have he : e = -(c ^ 2 * d) := by linarith
  subst he
  have hdk : d < 0 ∨ ∃ k : ℤ, p = k := Or.inr ⟨pk, hpi⟩
  have hQ0 : d + -(c ^ 2 * d) * t ^ 2 ≠ 0 := by
    rcases hQ.self_of_nhds with h | h
    · exact h.ne'
    · exact h.1
  have hd0 : d ≠ 0 := by
    rintro rfl
    simp at hQ0
  have hc0 : c ≠ 0 := by
    rintro rfl
    rw [zero_mul] at ht
    linarith
  have hQm : ∀ᶠ x in 𝓝 t, 0 < d + -(c ^ 2 * d) * x ^ 2 ∨
      d + -(c ^ 2 * d) * x ^ 2 ≠ 0 ∧ ∃ k : ℤ, p + -1 = ↑k :=
    hQ.mono fun x h => h.imp_right fun h => ⟨h.1, ⟨pk - 1, by push_cast; linarith⟩⟩
  have hUq : ∀ q : ℝ, ∀ᶠ x in 𝓝 t, 0 < 1 + c * x ∨ 1 + c * x ≠ 0 ∧ ∃ k : ℤ, q = ↑k :=
    fun q => hC'.mono fun x hx => Or.inl (by linarith)
  have hWq : ∀ q : ℝ, ∀ᶠ x in 𝓝 t, 0 < -1 + c * x ∨ -1 + c * x ≠ 0 ∧ ∃ k : ℤ, q = ↑k :=
    fun q => hC'.mono fun x hx => Or.inl (by linarith)
  refine ⟨?_, fun Φ i1 i2 => ⟨?_, ?_⟩⟩
  · repeat' apply And.intro
    all_goals first | assumption | exact hUq _ | exact hWq _
  · repeat' apply And.intro
    all_goals first | assumption | (right; exact ⟨by simpa using hd0, pk, hpi⟩) |
      (left; simp [hf0, hm1])
  have hU0 : 0 < 1 + c * t := by linarith
  have hW0 : 0 < -1 + c * t := by linarith
  have dQ : HasDerivAt (fun x => d + -(c ^ 2 * d) * x ^ 2) (-(c ^ 2 * d) * (2 * t)) t := by
    refine (((hasDerivAt_pow 2 t).const_mul (-(c ^ 2 * d))).const_add d).congr_deriv ?_
    push_cast
    ring
  have dF : HasDerivAt (fun x => f * x) f t := by simpa using (hasDerivAt_id t).const_mul f
  have dFm := dF.rpow_const (p := m + 1) (Or.inl hfx0)
  have dQp := dQ.rpow_const (p := p) (Or.inl hQ0)
  have dA := ((arcosh_d ht).const_mul b).const_add a
  simp only [sub_eq_add_neg, add_neg_cancel_right] at dFm dQp
  have main := ((((dFm.mul dQp).mul dA).const_mul (f * (m + 1))⁻¹).sub
    (i1.const_mul (b * c * (-d) ^ p * (f * (m + 1))⁻¹))).sub
      (i2.const_mul (2 * -(c ^ 2 * d) * p * (f ^ 2 * (m + 1))⁻¹))
  refine (main.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x => ?_)).congr_deriv ?_
  · simp only [Pi.mul_apply, Pi.sub_apply]
    ring
  · have u0 : √(1 + c * t) ≠ 0 := Real.sqrt_ne_zero'.2 hU0
    have w0 : √(-1 + c * t) ≠ 0 := Real.sqrt_ne_zero'.2 hW0
    have U0 : (1 + c * t) ^ p ≠ 0 := (Real.rpow_pos_of_pos hU0 p).ne'
    have W0 : (-1 + c * t) ^ p ≠ 0 := (Real.rpow_pos_of_pos hW0 p).ne'
    have eF1 : (f * t) ^ (m + 1) = (f * t) ^ m * (f * t) := Real.rpow_add_one hfx0 m
    have eF2 : (f * t) ^ (m + 2) = (f * t) ^ m * (f * t) * (f * t) := by
      rw [show m + 2 = m + 1 + 1 by ring, Real.rpow_add_one hfx0, eF1]
    have eQ : (d + -(c ^ 2 * d) * t ^ 2) ^ p =
        (d + -(c ^ 2 * d) * t ^ 2) ^ (p + -1) * (d + -(c ^ 2 * d) * t ^ 2) := by
      rw [← Real.rpow_add_one hQ0]
      ring_nf
    have hdp : (-d) ^ p = (d + -(c ^ 2 * d) * t ^ 2) ^ p * ((1 + c * t) ^ p * (-1 + c * t) ^ p)⁻¹ := by
      rw [qsplit ht hdk]
      field_simp
    simp only [Pi.mul_apply]
    rw [eF2, eF1, half_pow hU0, half_pow hW0, hdp, eQ]
    generalize (1 + c * t) ^ p = U at U0 ⊢
    generalize (-1 + c * t) ^ p = W at W0 ⊢
    generalize √(1 + c * t) = u at u0 ⊢
    generalize √(-1 + c * t) = w at w0 ⊢
    field_simp
    ring

end OSR.Rubi.Section7_2_4StatedArccosh
