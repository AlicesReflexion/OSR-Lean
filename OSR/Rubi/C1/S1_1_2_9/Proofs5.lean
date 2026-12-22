module

public import OSR.Calculus
public import OSR.FractionalPower.Functions
public import OSR.FractionalPower.HalfPowers
public import OSR.FractionalPower.InverseFunctions
public import OSR.FractionalPower.RealCounterexample
public import OSR.FractionalPower.Semantics
public import OSR.FractionalPower.Toolkit
public import OSR.Interp
public import OSR.Registry
public import OSR.Rubi.C1.S1.Lemmas
public import OSR.Rubi.C1.S1_1.Lemmas
public import OSR.Rubi.C1.S1_1_2_9.Lemmas
public import OSR.Rubi.C1.S1_1_2_9.Stated
public import OSR.Rubi.Stated.Common
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.General
public import OSRTest.Calculus

@[expose] public section
noncomputable section

/-! # Rubi section 1.1.2.9: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S1_1_2_9

section
open OSR OSR.Calculus OSR.FractionalPower RealCounterexample

/-- 1.1.2.9 #179 fails over `ℝ` at `e = 0`, `n = 3`, with `1` for every other parameter: the
integrand is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rule114_fractional_counterexample_real : ¬rule114.HoldsF .real :=
  by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    rule114 h (by simp [rule114, List.lookup])
    (fun s => if s = "e" then 0 else if s = "n" then 3 else 1)
    (by real_defined [rule114])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [rule114, h0, h0.ne', pow_pos h0 2])
  real_defined [rule114] at hΦ

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 1.1.2.9 #177: rewriting as the same integral. -/
theorem rubi1129r177_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" rule112.conditions
      rule112.body rule112.result
      rule112.integrals := by
  intro env hcs t hF
  simp [rule112, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "g" = g, env
    "m" = m, env "n" = n, env "p" = p at *
  simp only [K.pow_two] at *
  tauto

theorem rule112_fractional_real : rule112.HoldsF .real :=
  rubi1129r177_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rule112_fractional_complex : rule112.HoldsF .complex :=
  rubi1129r177_holdsF Interp.complex PowerExt.complex PowerCalc.complex

omit [CharZero 𝕜] in
/-- 1.1.2.9 #180: rewriting as the same integral. -/
theorem rubi1129r180_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" rule115.conditions
      rule115.body rule115.result
      rule115.integrals := by
  intro env _ t hF
  simp [rule115, DefinedF, evalF, recEnv] at hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "g" = g, env
    "m" = m, env "n" = n, env "p" = p at *
  simp only [K.pow_two] at *
  tauto

theorem rule115_fractional_real : rule115.HoldsF .real :=
  rubi1129r180_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rule115_fractional_complex : rule115.HoldsF .complex :=
  rubi1129r180_holdsF Interp.complex PowerExt.complex PowerCalc.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology

/-- 1.1.2.9 #176: `(f + g x)^n / ((d + e x) √(a + c x²))` with `n + 1/2` an integer is
`(f + g x)^(n+1/2) / (√(f + g x) √(a + c x²) (d + e x))`. -/
theorem rule110_fractional_real : rule110.HoldsF .real := by
  have K := PowerCalc.real
  change AntiderivRecHoldsF Interp.real PowerExt.real "x"
    rule110.conditions rule110.body
      rule110.result rule110.integrals
  intro env hcs t hF
  simp [rule110, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "g" = g,
    env "n" = n at *
  simp only [K.pow_neg_one, K.pow_two, Toolkit.real_pow_eq, Toolkit.real_powDefined_iff, Toolkit.real_root_two_eq, Toolkit.real_rootDefined_two_iff] at *
  obtain ⟨k0, hn⟩ := hcs
  rw [Interp.real.toInt?_eq] at hn
  obtain ⟨hU, hR, hS⟩ := hF
  have hU : ∀ᶠ x in 𝓝 t, 0 < f + g * x :=
    hU.mono fun x h => h.resolve_right fun ⟨_, hk⟩ => S1_1.not_int_of_half hn hk
  have hS : ∀ᶠ x in 𝓝 t, d + e * x ≠ 0 ∧ √(a + c * x ^ 2) ≠ 0 := hS.mono fun x h => by
    rcases h with h | h | ⟨h, -⟩
    exacts [h, mul_ne_zero_iff.1 h.ne', mul_ne_zero_iff.1 h]
  refine ⟨⟨⟨⟨hU.mono fun x h => h.le, hR⟩, (hU.and hS).mono fun x h =>
    Or.inl ⟨Real.sqrt_ne_zero'.2 h.1, h.2.2⟩⟩, hU.mono fun x h => Or.inl h,
    hS.mono fun x h => Or.inl h.1⟩, fun Φ i1 => i1.congr_deriv ?_⟩
  rw [mul_comm (d + e * t)]
  exact half_shift hU.self_of_nhds hS.self_of_nhds.2 hS.self_of_nhds.1

end

end OSR.Rubi.S1_1_2_9
