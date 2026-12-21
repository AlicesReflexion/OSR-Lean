module

public import OSR.FractionalPower.Functions
public import OSR.FractionalPower.InverseFunctions
public import OSR.Rubi.Stated.Section7_3_1
public import OSR.Rubi.Stated.Section7_3_1List

@[expose] public section

/-! # RUBI 7.3.1: `arctanh` in logarithmic form, mechanically stated rules

Proofs over `ℝ` under `fractional_powers/1` of rules stated in `OSR/Rubi/Stated/` that rewrite
`a + b arctanh u` as `a + b (ln(1 + u) - ln(1 - u)) / 2`, using `InvValues.real.arctanh_ln`; the two
integrands agree where `arctanh u` is defined, so the antiderivative of one serves the other. -/

namespace OSR.Rubi.Section7_3_1StatedLog

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

/-- `a + b arctanh u` in the logarithmic form of the rules. -/
private theorem key {a b u : ℝ} (h : Interp.real.fnDefined .arctanh u) :
    a + b * Interp.real.ln (1 + u) * 2⁻¹ + -(b * Interp.real.ln (1 + -u) * 2⁻¹) =
      a + b * Interp.real.fn .arctanh u := by
  rw [(InvValues.real.arctanh_ln u h).2.2]
  ring

/-- `x^(-k) c⁻¹ = (c x^k)⁻¹` for an integer `k`. -/
private theorem inv_form {x c : ℝ} (k : ℤ) :
    PowerExt.real.pow x (-(k : ℝ)) * c⁻¹ = (c * PowerExt.real.pow x k)⁻¹ := by
  change x ^ (-(k : ℝ)) * c⁻¹ = (c * x ^ (k : ℝ))⁻¹
  rw [show -(k : ℝ) = ((-k : ℤ) : ℝ) by push_cast; ring, Real.rpow_intCast, Real.rpow_intCast,
    zpow_neg, mul_inv, mul_comm]

/-- 7.3.1 #3: `arctanh u = (ln(1 + u) - ln(1 - u)) / 2` for `u = c xⁿ`. -/
theorem rubi731r3_holdsF_real : Rubi.Section7_3_1.rubi731r3.HoldsF .real := by
  change AntiderivRecHoldsF Interp.real PowerExt.real "x" Rubi.Section7_3_1.rubi731r3.conditions
    Rubi.Section7_3_1.rubi731r3.body Rubi.Section7_3_1.rubi731r3.result
      Rubi.Section7_3_1.rubi731r3.integrals
  intro env hcs t hF
  simp [Rubi.Section7_3_1.rubi731r3, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "n" = n, env "p" = p at *
  simp only [PowerCalc.real.pow_neg_one] at *
  obtain ⟨⟨hX, hT⟩, hP⟩ := hF
  refine ⟨⟨⟨⟨hX, hT.mono fun x h => (InvValues.real.arctanh_ln _ h).1⟩, hX,
    hT.mono fun x h => (InvValues.real.arctanh_ln _ h).2.1⟩,
      (hP.and hT).mono fun x h => by rw [key h.2]; exact h.1⟩, fun Φ i1 => ?_⟩
  rwa [key hT.self_of_nhds] at i1

/-- 7.3.1 #4: `arctanh u = (ln(1 + u) - ln(1 - u)) / 2` for `u = (c xⁿ)⁻¹ = x^(-n) / c`. -/
theorem rubi731r4_holdsF_real : Rubi.Section7_3_1.rubi731r4.HoldsF .real := by
  change AntiderivRecHoldsF Interp.real PowerExt.real "x" Rubi.Section7_3_1.rubi731r4.conditions
    Rubi.Section7_3_1.rubi731r4.body Rubi.Section7_3_1.rubi731r4.result
      Rubi.Section7_3_1.rubi731r4.integrals
  intro env hcs t hF
  simp [Rubi.Section7_3_1.rubi731r4, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "n" = n, env "p" = p at *
  simp only [PowerCalc.real.pow_neg_one] at *
  obtain ⟨-, -, ⟨k, hk⟩, -⟩ := hcs
  obtain rfl : n = k := (Interp.real.toInt?_eq _ _).1 hk
  obtain ⟨⟨⟨hX, hC⟩, hT⟩, hP⟩ := hF
  have hc : c ≠ 0 := by
    rcases hC.self_of_nhds with h | h
    · exact h.1
    · exact left_ne_zero_of_mul (h.elim (fun h => h.ne') fun h => h.1)
  have hXn : ∀ᶠ x in 𝓝 t, PowerExt.real.powDefined x (-(k : ℝ)) :=
    hX.mono fun x h => h.imp_right fun h => ⟨h.1, -k, by push_cast; ring⟩
  simp only [inv_form]
  refine ⟨⟨⟨⟨⟨hXn, Or.inl hc⟩, hT.mono fun x h => (InvValues.real.arctanh_ln _ h).1⟩,
    ⟨hXn, Or.inl hc⟩, hT.mono fun x h => (InvValues.real.arctanh_ln _ h).2.1⟩,
      (hP.and hT).mono fun x h => by rw [key h.2]; exact h.1⟩, fun Φ i1 => ?_⟩
  rw [key hT.self_of_nhds] at i1
  exact i1

/-- 7.3.1 #170: `arctanh u = (ln(1 + u) - ln(1 - u)) / 2` for `u = c xⁿ`. -/
theorem rubi731r170_holdsF_real : Rubi.Section7_3_1List.rubi731r170.HoldsF .real := by
  change AntiderivRecHoldsF Interp.real PowerExt.real "x"
    Rubi.Section7_3_1List.rubi731r170.conditions
    Rubi.Section7_3_1List.rubi731r170.body Rubi.Section7_3_1List.rubi731r170.result
      Rubi.Section7_3_1List.rubi731r170.integrals
  intro env hcs t hF
  simp [Rubi.Section7_3_1List.rubi731r170, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "n" = n, env "p" = p at *
  simp only [PowerCalc.real.pow_neg_one] at *
  obtain ⟨⟨hX, hT⟩, hP⟩ := hF
  refine ⟨⟨⟨⟨hX, hT.mono fun x h => (InvValues.real.arctanh_ln _ h).1⟩, hX,
    hT.mono fun x h => (InvValues.real.arctanh_ln _ h).2.1⟩,
      (hP.and hT).mono fun x h => by rw [key h.2]; exact h.1⟩, fun Φ i1 => ?_⟩
  rwa [key hT.self_of_nhds] at i1

/-- 7.3.1 #171: `arctanh u = (ln(1 + u) - ln(1 - u)) / 2` for `u = (c xⁿ)⁻¹ = x^(-n) / c`. -/
theorem rubi731r171_holdsF_real : Rubi.Section7_3_1List.rubi731r171.HoldsF .real := by
  change AntiderivRecHoldsF Interp.real PowerExt.real "x"
    Rubi.Section7_3_1List.rubi731r171.conditions
    Rubi.Section7_3_1List.rubi731r171.body Rubi.Section7_3_1List.rubi731r171.result
      Rubi.Section7_3_1List.rubi731r171.integrals
  intro env hcs t hF
  simp [Rubi.Section7_3_1List.rubi731r171, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "n" = n, env "p" = p at *
  simp only [PowerCalc.real.pow_neg_one] at *
  obtain ⟨-, -, ⟨k, hk⟩⟩ := hcs
  obtain rfl : n = k := (Interp.real.toInt?_eq _ _).1 hk
  obtain ⟨⟨⟨hX, hC⟩, hT⟩, hP⟩ := hF
  have hc : c ≠ 0 := by
    rcases hC.self_of_nhds with h | h
    · exact h.1
    · exact left_ne_zero_of_mul (h.elim (fun h => h.ne') fun h => h.1)
  have hXn : ∀ᶠ x in 𝓝 t, PowerExt.real.powDefined x (-(k : ℝ)) :=
    hX.mono fun x h => h.imp_right fun h => ⟨h.1, -k, by push_cast; ring⟩
  simp only [inv_form]
  refine ⟨⟨⟨⟨⟨hXn, Or.inl hc⟩, hT.mono fun x h => (InvValues.real.arctanh_ln _ h).1⟩,
    ⟨hXn, Or.inl hc⟩, hT.mono fun x h => (InvValues.real.arctanh_ln _ h).2.1⟩,
      (hP.and hT).mono fun x h => by rw [key h.2]; exact h.1⟩, fun Φ i1 => ?_⟩
  rw [key hT.self_of_nhds] at i1
  exact i1

/-- 7.3.1 #176: `arctanh u = (ln(1 + u) - ln(1 - u)) / 2` for `u = c xⁿ`, times `(d x)^m`. -/
theorem rubi731r176_holdsF_real : Rubi.Section7_3_1List.rubi731r176.HoldsF .real := by
  change AntiderivRecHoldsF Interp.real PowerExt.real "x"
    Rubi.Section7_3_1List.rubi731r176.conditions Rubi.Section7_3_1List.rubi731r176.body
      Rubi.Section7_3_1List.rubi731r176.result Rubi.Section7_3_1List.rubi731r176.integrals
  intro env hcs t hF
  simp [Rubi.Section7_3_1List.rubi731r176, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m, env "n" = n,
    env "p" = p at *
  simp only [PowerCalc.real.pow_neg_one] at *
  obtain ⟨hD, ⟨hX, hT⟩, hP⟩ := hF
  refine ⟨⟨hD, ⟨⟨hX, hT.mono fun x h => (InvValues.real.arctanh_ln _ h).1⟩, hX,
    hT.mono fun x h => (InvValues.real.arctanh_ln _ h).2.1⟩,
      (hP.and hT).mono fun x h => by rw [key h.2]; exact h.1⟩, fun Φ i1 => ?_⟩
  rwa [key hT.self_of_nhds] at i1

/-- 7.3.1 #177: `arctanh u = (ln(1 + u) - ln(1 - u)) / 2` for `u = (c xⁿ)⁻¹`, times `(d x)^m`. -/
theorem rubi731r177_holdsF_real : Rubi.Section7_3_1List.rubi731r177.HoldsF .real := by
  change AntiderivRecHoldsF Interp.real PowerExt.real "x"
    Rubi.Section7_3_1List.rubi731r177.conditions Rubi.Section7_3_1List.rubi731r177.body
      Rubi.Section7_3_1List.rubi731r177.result Rubi.Section7_3_1List.rubi731r177.integrals
  intro env hcs t hF
  simp [Rubi.Section7_3_1List.rubi731r177, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m, env "n" = n,
    env "p" = p at *
  simp only [PowerCalc.real.pow_neg_one] at *
  obtain ⟨-, -, -, ⟨k, hk⟩⟩ := hcs
  obtain rfl : n = k := (Interp.real.toInt?_eq _ _).1 hk
  obtain ⟨hD, ⟨⟨hX, hC⟩, hT⟩, hP⟩ := hF
  have hc : c ≠ 0 := by
    rcases hC.self_of_nhds with h | h
    · exact h.1
    · exact left_ne_zero_of_mul (h.elim (fun h => h.ne') fun h => h.1)
  have hXn : ∀ᶠ x in 𝓝 t, PowerExt.real.powDefined x (-(k : ℝ)) :=
    hX.mono fun x h => h.imp_right fun h => ⟨h.1, -k, by push_cast; ring⟩
  simp only [inv_form]
  refine ⟨⟨hD, ⟨⟨⟨hXn, Or.inl hc⟩, hT.mono fun x h => (InvValues.real.arctanh_ln _ h).1⟩,
    ⟨hXn, Or.inl hc⟩, hT.mono fun x h => (InvValues.real.arctanh_ln _ h).2.1⟩,
      (hP.and hT).mono fun x h => by rw [key h.2]; exact h.1⟩, fun Φ i1 => ?_⟩
  rw [key hT.self_of_nhds] at i1
  exact i1

end OSR.Rubi.Section7_3_1StatedLog
