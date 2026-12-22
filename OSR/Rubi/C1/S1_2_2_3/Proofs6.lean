module

public import OSR.Calculus
public import OSR.FractionalPower.Functions
public import OSR.FractionalPower.RealCounterexample
public import OSR.FractionalPower.Semantics
public import OSR.FractionalPower.Toolkit
public import OSR.Interp
public import OSR.Registry
public import OSR.Rubi.C1.S1_2_2_3.Lemmas
public import OSR.Rubi.C1.S1_2_2_3.Stated
public import OSR.Rubi.Stated.Common
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.General
public import OSR.Toolkit.TrinomialProducts
public import OSRTest.Calculus

@[expose] public section
noncomputable section

/-! # Rubi section 1.2.2.3: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S1_2_2_3

section
open OSR OSR.Calculus OSR.FractionalPower RealCounterexample

/-- 1.2.2.3 #95 fails over `ℝ` at `a = -1/16` and `d = -1/4`, with `1` for every other parameter:
  the integrand is
defined near `x = 1`, and the result divides by zero. -/
theorem listRule95_fractional_counterexample_real : ¬listRule95.HoldsF .real := by
  intro h
  have r1 : Interp.real.root 1 2 = 1 := root_sq (by norm_num) (by norm_num)
  have r2 : Interp.real.root (1 / 16) 2 = 1 / 4 := root_sq (by norm_num) (by norm_num)
  obtain ⟨Φ, hΦ⟩ := rec_defined listRule95 h
    (by simp [listRule95, List.lookup])
    (fun s => if s = "a" then -1 / 16 else if s = "d" then -1 / 4 else 1)
    (by simp [listRule95, CondF, DefinedF, evalF, real_lt]; norm_num)
    (fun v h1 h2 => by
      obtain ⟨h0, k1, k2, k3, k4⟩ := pow_bounds h1 h2
      have h3 : 0 < -1 / 16 + v ^ 4 := by linarith
      have h4 : 0 < -1 / 4 + v ^ 2 := by linarith
      simp [listRule95, DefinedF, evalF, Toolkit.real_pow_four, real_rootDefined, real_pow,
        h3.le, h0.ne']
      simp [real_root_ne h3, h4.ne'])
  simp [listRule95, DefinedF, evalF, recEnv, real_rootDefined,
    real_powDefined] at hΦ
  norm_num [r1, r2] at hΦ

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology

/-- 1.2.2.3 #93: the square root of the quartic is a product of two square roots. -/
theorem listRule93_fractional_real : listRule93.HoldsF .real := by
  have K := PowerCalc.real
  change AntiderivRecHoldsF Interp.real PowerExt.real "x" listRule93.conditions
    listRule93.body listRule93.result
      listRule93.integrals
  intro env hcs t hF
  simp [listRule93, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e at *
  simp only [K.pow_neg_one, K.pow_two] at *
  simp only [Toolkit.real_pow_four, Toolkit.real_powDefined_iff, Toolkit.real_lt_iff, Toolkit.real_root_two_eq, Toolkit.real_rootDefined_two_iff] at *
  obtain ⟨h1, h2⟩ := hF
  obtain ⟨ha, hc⟩ := hcs
  have hp : ∀ᶠ x in 𝓝 t, 0 < a + c * x ^ 4 :=
    h2.mono fun x h => Toolkit.pos_of_sqrt_ne_zero (right_ne_zero_of_mul (Toolkit.base_ne_zero_of_neg_one_power (fun h => mul_ne_zero h.1 h.2) h))
  have hs := hp.mono fun x h => split_r hc ha h
  have hr : (0 : ℝ) ≤ -(a * c) := by nlinarith
  have hc' : 0 < √(-c) := Real.sqrt_pos.2 (by linarith)
  refine ⟨⟨⟨⟨hr, hs.mono fun x h => h.1.le⟩, hr, hs.mono fun x h => h.2.1.le⟩, ?_⟩,
    fun Φ i => ⟨by linarith, ?_⟩⟩
  · filter_upwards [hs, h2] with x h h'
    exact Or.inl ⟨⟨left_ne_zero_of_mul (Toolkit.base_ne_zero_of_neg_one_power (fun h => mul_ne_zero h.1 h.2) h'),
      (Real.sqrt_pos.2 h.1).ne'⟩, (Real.sqrt_pos.2 h.2.1).ne'⟩
  refine (i.const_mul _).congr_deriv ?_
  have he := hs.self_of_nhds.2.2
  have s0 := (Real.sqrt_pos.2 hp.self_of_nhds).ne'
  have d0 := left_ne_zero_of_mul (Toolkit.base_ne_zero_of_neg_one_power (fun h => mul_ne_zero h.1 h.2) h2.self_of_nhds)
  rw [mul_assoc (d + e * t ^ 2), he]
  field_simp

end

end OSR.Rubi.S1_2_2_3
