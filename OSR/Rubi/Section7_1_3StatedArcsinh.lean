module

public import OSR.FractionalPower.Functions
public import OSR.Rubi.Stated.Section7_1_3

@[expose] public section

/-! # RUBI 7.1.3: `(d + e x²)^p (a + b arcsinh (c x))^n`, mechanically stated rules

Proofs over `ℝ` under `fractional_powers/1` of rules stated in `OSR/Rubi/Stated/`. With `e = c² d`
the base `d + e x²` is `d (1 + c² x²)`; a power `3/2` (not an integer) forces it to be positive, so
`d > 0` and `√(d + e x²) = √d √(1 + c² x²)`. -/

namespace OSR.Rubi.Section7_1_3StatedArcsinh

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

private theorem pow_r (u p : ℝ) : PowerExt.real.pow u p = u ^ p := rfl
private theorem def_r (u p : ℝ) :
    PowerExt.real.powDefined u p ↔ 0 < u ∨ u ≠ 0 ∧ ∃ k : ℤ, p = k := Iff.rfl
private theorem at_r (u : ℝ) : Interp.real.fn .arcsinh u = Real.arsinh u := rfl
private theorem root_r (u : ℝ) : Interp.real.root u 2 = Real.sqrt u := rfl
private theorem rootDef_r (u : ℝ) : Interp.real.rootDefined u 2 ↔ 0 ≤ u := by
  simp [Interp.real, intValue?_eq]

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

/-- `arsinh (c x)` has derivative `c / √(1 + c² x²)`. -/
private theorem arsinh_d (c t : ℝ) :
    HasDerivAt (fun w => Real.arsinh (c * w)) (c * (Real.sqrt (1 + c ^ 2 * t ^ 2))⁻¹) t := by
  have hA := (Real.hasDerivAt_arsinh (c * t)).comp t ((hasDerivAt_id' t).const_mul c)
  refine hA.congr_deriv ?_
  rw [mul_pow]
  ring

/-- 7.1.3 #5, recurrence for `(a + b arsinh(c x))^n / (d + e x²)^(3/2)` with `e = c² d`: the
base is positive, so `d > 0` and `√(d + e x²) = √d √(1 + c² x²)`. -/
theorem rubi713r5_holdsF_real : Rubi.Section7_1_3.rubi713r5.HoldsF .real := by
  have K := PowerCalc.real
  change AntiderivRecHoldsF Interp.real PowerExt.real "x" Rubi.Section7_1_3.rubi713r5.conditions
    Rubi.Section7_1_3.rubi713r5.body Rubi.Section7_1_3.rubi713r5.result
      Rubi.Section7_1_3.rubi713r5.integrals
  intro env hcs t hF
  simp [Rubi.Section7_1_3.rubi713r5, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "n" = n at *
  simp only [K.pow_neg_one, K.pow_two] at *
  simp only [pow_r, def_r, at_r, root_r, rootDef_r] at *
  obtain ⟨⟨hS, hA⟩, hQd, -⟩ := hF
  obtain ⟨he, hn⟩ := hcs
  change 0 < n at hn
  subst he
  have hQp : ∀ᶠ x in 𝓝 t, 0 < d + c ^ 2 * d * x ^ 2 := hQd.mono fun x h => pos_of_three_halves h
  have hd : 0 < d := by
    have h0 := hQp.self_of_nhds
    rw [show d + c ^ 2 * d * t ^ 2 = d * (1 + c ^ 2 * t ^ 2) by ring] at h0
    exact pos_of_mul_pos_left h0 (by positivity)
  have key : ∀ x, √(d + c ^ 2 * d * x ^ 2) = √d * √(1 + c ^ 2 * x ^ 2) := by
    intro x
    rw [show d + c ^ 2 * d * x ^ 2 = d * (1 + c ^ 2 * x ^ 2) by ring, Real.sqrt_mul hd.le]
  have hA1 : ∀ᶠ x in 𝓝 t, 0 < a + b * Real.arsinh (c * x) ∨
      a + b * Real.arsinh (c * x) ≠ 0 ∧ ∃ k : ℤ, n + -1 = ↑k :=
    hA.mono fun x h => h.imp_right fun h =>
      ⟨h.1, h.2.elim fun k hk => ⟨k - 1, by push_cast; linarith⟩⟩
  have hV1 : ∀ᶠ x in 𝓝 t, ¬1 + c ^ 2 * x ^ 2 = 0 ∨ 0 < 1 + c ^ 2 * x ^ 2 ∨
      1 + c ^ 2 * x ^ 2 ≠ 0 ∧ ∃ k : ℤ, (-1 : ℝ) = ↑k :=
    Filter.Eventually.of_forall fun x => Or.inl (by positivity)
  have hR : ∀ᶠ x in 𝓝 t, 0 ≤ d + c ^ 2 * d * x ^ 2 := hQp.mono fun x h => h.le
  have hRV : ∀ᶠ x in 𝓝 t, 0 ≤ 1 + c ^ 2 * x ^ 2 :=
    Filter.Eventually.of_forall fun x => by positivity
  have hdQ : ∀ᶠ x in 𝓝 t, ¬d = 0 ∧ ¬√(d + c ^ 2 * d * x ^ 2) = 0 ∨
      0 < d * √(d + c ^ 2 * d * x ^ 2) ∨
        d * √(d + c ^ 2 * d * x ^ 2) ≠ 0 ∧ ∃ k : ℤ, (-1 : ℝ) = ↑k :=
    hQp.mono fun x h => Or.inl ⟨hd.ne', (Real.sqrt_pos.2 h).ne'⟩
  have hd' : ¬d = 0 ∨ 0 < d ∨ d ≠ 0 ∧ ∃ k : ℤ, (-1 : ℝ) = ↑k := Or.inl hd.ne'
  have hsq : ∀ᶠ x in 𝓝 t, ¬√(d + c ^ 2 * d * x ^ 2) = 0 ∨ 0 < √(d + c ^ 2 * d * x ^ 2) ∨
      √(d + c ^ 2 * d * x ^ 2) ≠ 0 ∧ ∃ k : ℤ, (-1 : ℝ) = ↑k :=
    hQp.mono fun x h => Or.inl (Real.sqrt_pos.2 h).ne'
  refine ⟨?_, fun Φ i1 => ⟨?_, ?_⟩⟩
  · repeat' apply And.intro
    all_goals assumption
  · repeat' apply And.intro
    all_goals assumption
  have hQt := hQp.self_of_nhds
  have hV0 : 0 < 1 + c ^ 2 * t ^ 2 := by positivity
  have hA0 : a + b * Real.arsinh (c * t) ≠ 0 := by
    rcases hA.self_of_nhds with h | h
    · exact h.ne'
    · exact h.1
  have dQ : HasDerivAt (fun x => d + c ^ 2 * d * x ^ 2) (c ^ 2 * d * (2 * t)) t := by
    refine (((hasDerivAt_pow 2 t).const_mul (c ^ 2 * d)).const_add d).congr_deriv ?_
    push_cast
    ring
  have hs0 : d * √(d + c ^ 2 * d * t ^ 2) ≠ 0 := mul_ne_zero hd.ne' (Real.sqrt_pos.2 hQt).ne'
  have dS := ((dQ.sqrt hQt.ne').const_mul d).inv hs0
  have dP := (((arsinh_d c t).const_mul b).const_add a).rpow_const (p := n) (Or.inl hA0)
  simp only [sub_eq_add_neg] at dP
  have main := (((hasDerivAt_id t).mul dP).mul dS).sub (i1.const_mul (b * c * n * d⁻¹ * (√d)⁻¹))
  have hk : √d ≠ 0 := Real.sqrt_ne_zero'.2 hd
  refine (main.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x => ?_)).congr_deriv ?_
  · have v0 : √(1 + c ^ 2 * x ^ 2) ≠ 0 := Real.sqrt_ne_zero'.2 (by positivity)
    simp only [Pi.mul_apply, Pi.sub_apply, Pi.inv_apply, id]
    rw [key x]
    generalize √(1 + c ^ 2 * x ^ 2) = v at v0 ⊢
    field_simp
    ring
  · have e32 : (d + c ^ 2 * d * t ^ 2) ^ (3 * 2⁻¹ : ℝ) =
        (d + c ^ 2 * d * t ^ 2) * √(d + c ^ 2 * d * t ^ 2) := by
      rw [show (3 : ℝ) * 2⁻¹ = 1 + 1 / 2 by norm_num, Real.rpow_add hQt, Real.rpow_one,
        Real.sqrt_eq_rpow]
    have v0 : √(1 + c ^ 2 * t ^ 2) ≠ 0 := Real.sqrt_ne_zero'.2 hV0
    have hv := Real.sq_sqrt hV0.le
    have hk2 := Real.sq_sqrt hd.le
    have hV1 : 1 + c ^ 2 * t ^ 2 ≠ 0 := hV0.ne'
    simp only [Pi.mul_apply, Pi.inv_apply, id]
    rw [e32, key t]
    field_simp
    ring_nf
    rw [hk2, show √(1 + c ^ 2 * t ^ 2) ^ 3 = √(1 + c ^ 2 * t ^ 2) ^ 2 * √(1 + c ^ 2 * t ^ 2) by
      ring,
      hv]
    ring

end OSR.Rubi.Section7_1_3StatedArcsinh
