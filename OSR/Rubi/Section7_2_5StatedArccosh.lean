module

public import OSR.FractionalPower.Functions
public import OSR.FractionalPower.InverseFunctions
public import OSR.Rubi.Stated.Section7_2_5

@[expose] public section

/-! # RUBI 7.2.5: `u (a + b arccosh (c x))^n`, mechanically stated rules

Proofs over `ℝ` under `fractional_powers/1` of rules stated in `OSR/Rubi/Stated/`: the substitution
`x = cosh(u) / c`, by the chain rule through `arcosh (c x)` and `CoshValues.real`. -/

namespace OSR.Rubi.Section7_2_5StatedArccosh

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

/-- 7.2.5 #4, the substitution `x = cosh(u) / c` for an integer `m > 0`: at `u = arcosh(c x)`,
`cosh u = c x` and `sinh u = √(-1 + c x) √(1 + c x)`. -/
theorem rubi725r4_holdsF_real : Rubi.Section7_2_5.rubi725r4.HoldsF .real := by
  have K := PowerCalc.real
  change AntiderivSubstHoldsF Interp.real PowerExt.real "x" Rubi.Section7_2_5.rubi725r4.conditions
    Rubi.Section7_2_5.rubi725r4.body Rubi.Section7_2_5.rubi725r4.result
      Rubi.Section7_2_5.rubi725r4.integrals Rubi.Section7_2_5.rubi725r4.substs
  intro env hcs t hF
  simp [Rubi.Section7_2_5.rubi725r4, CondF, DefinedF, evalF, substEnvF, substAtF] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m,
    env "n" = n at *
  simp only [K.pow_neg_one] at *
  simp only [pow_r, def_r, atd_r, lt_r] at *
  obtain ⟨⟨k, hk⟩, -⟩ := hcs
  obtain rfl : m = k := (Interp.real.toInt?_eq _ _).1 hk
  obtain ⟨hD, hC, hA⟩ := hF
  have ht := one_lt_of_ev hC
  have hc : c ≠ 0 := by
    rintro rfl
    rw [zero_mul] at ht
    linarith
  have hD0 : d + e * t ≠ 0 := by
    rcases hD.self_of_nhds with h | h
    · exact h.ne'
    · exact h.1
  have hA0 : a + b * Real.arcosh (c * t) ≠ 0 := by
    rcases hA.self_of_nhds with h | h
    · exact h.ne'
    · exact h.1
  have hch : Interp.real.fn .cosh (Real.arcosh (c * t)) = c * t :=
    CoshValues.real.cosh_arccosh _ ht.le
  have hsh : Interp.real.fn .sinh (Real.arcosh (c * t)) = √(-1 + c * t) * √(1 + c * t) :=
    CoshValues.real.sinh_arccosh _ ht.le
  have hcf : Interp.real.fn .cosh = Real.cosh := rfl
  have hu1 : ∀ᶠ x in 𝓝 (Real.arcosh (c * t)), 0 < a + b * x ∨ a + b * x ≠ 0 ∧ ∃ j : ℤ, n = ↑j := by
    have hc1 : ContinuousAt (fun x : ℝ => a + b * x) (Real.arcosh (c * t)) := by fun_prop
    rcases hA.self_of_nhds with h | h
    · exact (hc1.eventually (lt_mem_nhds h)).mono fun x hx => Or.inl hx
    · exact (hc1.eventually_ne h.1).mono fun x hx => Or.inr ⟨hx, h.2⟩
  have hu2 : ∀ᶠ x in 𝓝 (Real.arcosh (c * t)), 0 < c * d + e * Interp.real.fn .cosh x ∨
      c * d + e * Interp.real.fn .cosh x ≠ 0 ∧ ∃ j : ℤ, (k : ℝ) = ↑j := by
    have hc1 : ContinuousAt (fun x : ℝ => c * d + e * Real.cosh x) (Real.arcosh (c * t)) := by
      fun_prop
    have h0 : c * d + e * Real.cosh (Real.arcosh (c * t)) ≠ 0 := by
      rw [← hcf, hch, show c * d + e * (c * t) = c * (d + e * t) by ring]
      exact mul_ne_zero hc hD0
    exact (hc1.eventually_ne h0).mono fun x hx => Or.inr ⟨hx, k, rfl⟩
  have hck : c ^ ((k : ℝ) + 1) = c ^ (k : ℝ) * c := Real.rpow_add_one hc _
  refine ⟨⟨hC, ⟨hu1, Filter.Eventually.of_forall fun x => by simp [Interp.real]⟩,
    Filter.Eventually.of_forall fun x => by simp [Interp.real], hu2⟩, fun Φ i1 => ⟨?_, ?_⟩⟩
  · refine ⟨Or.inr ⟨hc, k + 1, by push_cast; ring⟩, Or.inl ?_⟩
    rw [hck, Real.rpow_intCast]
    exact mul_ne_zero (zpow_ne_zero _ hc) hc
  refine ((i1.comp t (arcosh_d ht)).const_mul _).congr_deriv ?_
  rw [hch, hsh, hck, show c * d + e * (c * t) = c * (d + e * t) by ring, Real.rpow_intCast,
    Real.rpow_intCast, Real.rpow_intCast, mul_zpow]
  have hU0 : 0 < 1 + c * t := by linarith
  have hW0 : 0 < -1 + c * t := by linarith
  have u0 : √(1 + c * t) ≠ 0 := Real.sqrt_ne_zero'.2 hU0
  have w0 : √(-1 + c * t) ≠ 0 := Real.sqrt_ne_zero'.2 hW0
  have z0 : c ^ k ≠ 0 := zpow_ne_zero _ hc
  field_simp

end OSR.Rubi.Section7_2_5StatedArccosh
