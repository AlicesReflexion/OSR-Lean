module

public import OSR.Heads.EllipticF
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

@[expose] public section

/-!
# `EllipticPi`

`Π(n; φ | m) = ∫_0^φ dθ / ((1 - n sin² θ) √(1 - m sin² θ))`, the incomplete elliptic integral of the
third kind.  Three arguments, in Mathematica's order: the characteristic `n`, the amplitude `φ`,
then the parameter `m` (the square of the modulus `k`).

It is given a meaning over ℝ only.  There (`RealEllipticPiDomain`) it is defined where
`1 - m sin² θ > 0` for every `θ` between `0` and `φ`, as for `EllipticF`, and `1 - n sin² φ ≠ 0`,
and for `n = 1` only when `|φ| < π/2`.  For `n > 1` the integrand has simple poles, and past them
the function is the Cauchy principal value of the integral, as in Mathematica.  The definition
writes it without a limit, by the change of characteristic `n ↦ m/n` (DLMF 19.7.9):
`Π(n; φ | m) = F(φ | m) - Π(m/n; φ | m) + log |(Δ cos φ + p sin φ) / (Δ cos φ - p sin φ)| / (2 p)`,
`Δ = √(1 - m sin² φ)`, `p = √((n - 1) (1 - m/n))`.  (For `1 < n ≤ m` no pole is in the domain.)
The derivative in `φ` is the integrand wherever the function is defined
(`hasDerivAt_realEllipticPi`).  That the formula is the principal value is not proved here.

Over ℂ, Mathematica's `EllipticPi[n, φ, m]` is not continuous where its integrand is: at
`(n, φ, m) = (2.75, 1.30 - 0.55 i, 1.97 + 2.28 i)`, where neither `1 - n sin² φ` nor
`1 - m sin² φ` is near `(-∞, 0]`, it differs from the integral along the path of
`OSR.Toolkit.ampIntegral` by the residue `π √n / √((1 - n) (n - m))`, and so it does at 13 of 120
random points with `|Re φ| < π/2`, and at some with real `n` and `m`.  No meaning over ℂ is given
until a domain is found on which the two agree.

Convention: Mathematica's `EllipticPi[n, φ, m]`.  Checked numerically with Wolfram Engine 15.0 at
90 random points of the domain with `n` in `[-3, 5]`, `m` in `[-3, 2.5]`, and `|φ| ≤ 7`, and at
`(1.7, 1.2, 0.3)`, `(1.7, -4, 0.3)`, `(1.7, π/2, 0.3)`, and `(1, 1.2, 0.3)`; at `(1, 2, 0.3)`
Mathematica gives `ComplexInfinity`.
-/

namespace OSR.Heads

open OSR.Toolkit MeasureTheory Set

/-- The triples `(n, φ, m)` with `1 - m sin² θ > 0` for all `θ` between `0` and `φ` and
`1 - n sin² φ ≠ 0`, without `|φ| ≥ π/2` for `n = 1`. -/
def RealEllipticPiDomain (n φ m : ℝ) : Prop :=
  RealEllipticDomain φ m ∧ 1 - n * Real.sin φ ^ 2 ≠ 0 ∧ (n = 1 → |φ| < Real.pi / 2)

/-- `∫_0^φ dθ / ((1 - n sin² θ) √(1 - m sin² θ))`. -/
noncomputable def ellipticPiIntegral (n φ m : ℝ) : ℝ :=
  ∫ θ in (0 : ℝ)..φ, ((1 - n * Real.sin θ ^ 2) * √(1 - m * Real.sin θ ^ 2))⁻¹

theorem hasDerivAt_ellipticPiIntegral {n φ m : ℝ} (hn : RealEllipticDomain φ n)
    (hm : RealEllipticDomain φ m) : HasDerivAt (fun x => ellipticPiIntegral n x m)
      ((1 - n * Real.sin φ ^ 2) * √(1 - m * Real.sin φ ^ 2))⁻¹ φ := by
  have hc : ∀ x, 0 < 1 - n * Real.sin x ^ 2 → 0 < 1 - m * Real.sin x ^ 2 →
      ContinuousAt (fun θ => ((1 - n * Real.sin θ ^ 2) * √(1 - m * Real.sin θ ^ 2))⁻¹) x :=
    fun x h1 h2 => ContinuousAt.inv₀ (by fun_prop) (mul_pos h1 (Real.sqrt_pos.2 h2)).ne'
  exact hasDerivAt_integral_of_segment (hc _ hn.pos hm.pos)
    (fun t ht => hc _ (hn t ht) (hm t ht)) (by fun_prop)

/-- The elementary part of the change of characteristic.  (`Real.log x` is `log |x|`.) -/
noncomputable def ellipticPiLog (n φ m : ℝ) : ℝ :=
  let p := √((n - 1) * (1 - m / n))
  let Δ := √(1 - m * Real.sin φ ^ 2)
  (Real.log (Δ * Real.cos φ + p * Real.sin φ) - Real.log (Δ * Real.cos φ - p * Real.sin φ)) /
    (2 * p)

/-- `Π(n; φ | m)` over ℝ. -/
noncomputable def realEllipticPi (n φ m : ℝ) : ℝ :=
  if 1 < n ∧ m < n then realEllipticF φ m - ellipticPiIntegral (m / n) φ m + ellipticPiLog n φ m
  else ellipticPiIntegral n φ m

theorem hasDerivAt_ellipticPiLog {n φ m : ℝ} (hn : 1 < n) (hmn : m < n)
    (hm : 0 < 1 - m * Real.sin φ ^ 2) (h : 1 - n * Real.sin φ ^ 2 ≠ 0)
    (hN : 1 - m / n * Real.sin φ ^ 2 ≠ 0) :
    HasDerivAt (fun x => ellipticPiLog n x m)
      (((1 - m * Real.sin φ ^ 2) + m * Real.sin φ ^ 2 * Real.cos φ ^ 2) /
        (√(1 - m * Real.sin φ ^ 2) * ((1 - n * Real.sin φ ^ 2) * (1 - m / n * Real.sin φ ^ 2))))
      φ := by
  have hn0 : 0 < n := by linarith
  have hp : 0 < (n - 1) * (1 - m / n) :=
    mul_pos (by linarith) (sub_pos.2 ((div_lt_one hn0).2 hmn))
  have hp0 := (Real.sqrt_pos.2 hp).ne'
  have hp2 := Real.sq_sqrt hp.le
  have hD0 := (Real.sqrt_pos.2 hm).ne'
  have hD2 := Real.sq_sqrt hm.le
  have hs := Real.sin_sq_add_cos_sq φ
  have hDd : HasDerivAt (fun x => √(1 - m * Real.sin x ^ 2))
      (-(m * (2 * Real.sin φ * Real.cos φ)) / (2 * √(1 - m * Real.sin φ ^ 2))) φ := by
    refine HasDerivAt.sqrt ?_ hm.ne'
    simpa using (((Real.hasDerivAt_sin φ).pow 2).const_mul m).const_sub 1
  unfold ellipticPiLog
  dsimp only
  generalize √((n - 1) * (1 - m / n)) = p at *
  have hX := hDd.fun_mul (Real.hasDerivAt_cos φ)
  have hY := (Real.hasDerivAt_sin φ).const_mul p
  obtain ⟨D, hD⟩ : ∃ D, D = √(1 - m * Real.sin φ ^ 2) := ⟨_, rfl⟩
  rw [← hD] at hD0 hD2 hX ⊢
  have hAB : (D * Real.cos φ + p * Real.sin φ) * (D * Real.cos φ - p * Real.sin φ) =
      (1 - n * Real.sin φ ^ 2) * (1 - m / n * Real.sin φ ^ 2) := by
    have h1 : (D * Real.cos φ + p * Real.sin φ) * (D * Real.cos φ - p * Real.sin φ) =
        D ^ 2 * Real.cos φ ^ 2 - p ^ 2 * Real.sin φ ^ 2 := by ring
    rw [h1, hD2, hp2, Real.cos_sq']
    field_simp
    ring
  have hAB0 := hAB ▸ mul_ne_zero h hN
  have hA := left_ne_zero_of_mul hAB0
  have hB := right_ne_zero_of_mul hAB0
  refine ((((hX.fun_add hY).log (by simpa only [← hD] using hA)).fun_sub
    ((hX.fun_sub hY).log (by simpa only [← hD] using hB))).div_const
    (2 * p)).congr_deriv ?_
  simp only [← hD]
  rw [← hAB, ← hD2]
  clear hX hY hAB hAB0 hDd h hN hm hD hD2
  generalize Real.sin φ = s at *
  generalize Real.cos φ = c at *
  rw [div_sub_div _ _ hA hB, div_div, div_eq_div_iff
    (mul_ne_zero (mul_ne_zero hA hB) (mul_ne_zero two_ne_zero hp0))
    (mul_ne_zero hD0 (mul_ne_zero hA hB))]
  field_simp
  linear_combination (2 * p * D ^ 2 * (D ^ 2 * c ^ 2 - p ^ 2 * s ^ 2)) * hs

theorem hasDerivAt_realEllipticPi {n φ m : ℝ} (h : RealEllipticPiDomain n φ m) :
    HasDerivAt (fun x => realEllipticPi n x m)
      ((1 - n * Real.sin φ ^ 2) * √(1 - m * Real.sin φ ^ 2))⁻¹ φ := by
  obtain ⟨hm, h0, h1⟩ := h
  unfold realEllipticPi
  by_cases hn : 1 < n ∧ m < n
  · simp only [hn, and_self, ite_true]
    have hn0 : 0 < n := by linarith [hn.1]
    have hN := realEllipticDomain_of_lt_one ((div_lt_one hn0).2 hn.2) φ
    refine (((hasDerivAt_realEllipticF hm).fun_sub (hasDerivAt_ellipticPiIntegral hN hm)).fun_add
      (hasDerivAt_ellipticPiLog hn.1 hn.2 hm.pos h0 hN.pos.ne')).congr_deriv ?_
    have hD0 := (Real.sqrt_pos.2 hm.pos).ne'
    have hN0 := hN.pos.ne'
    generalize √(1 - m * Real.sin φ ^ 2) = D at *
    rw [Real.cos_sq']
    have hnm : m = m / n * n := by field_simp
    generalize m / n = N at *
    subst hnm
    generalize Real.sin φ = s at *
    have h0' : 1 - s ^ 2 * n ≠ 0 := by rwa [mul_comm]
    field_simp
    ring
  · simp only [hn, ite_false]
    refine hasDerivAt_ellipticPiIntegral ?_ hm
    rcases lt_trichotomy n 1 with h2 | rfl | h2
    · exact realEllipticDomain_of_lt_one h2 φ
    · have h3 := abs_lt.1 (h1 rfl)
      refine realEllipticDomain_of_abs_le h3.1.le h3.2.le (lt_of_le_of_ne ?_ (Ne.symm h0))
      linarith [Real.sin_sq_le_one φ]
    · intro t ht
      have h3 : n ≤ m := not_lt.1 fun h3 => hn ⟨h2, h3⟩
      nlinarith [hm t ht, mul_le_mul_of_nonneg_right h3 (sq_nonneg (Real.sin (t * φ)))]

/-- RUBI's `EllipticPi[n, φ, m]`. -/
noncomputable def ellipticPi : HeadSem where
  sym := ⟨"rubi1", "EllipticPi"⟩
  real := some (.point (fun xs => match xs with | [n, φ, m] => realEllipticPi n φ m | _ => 0)
    (fun xs => match xs with | [n, φ, m] => RealEllipticPiDomain n φ m | _ => False))

end OSR.Heads
