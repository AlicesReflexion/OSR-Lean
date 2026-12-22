module

public import OSR.Calculus
public import OSR.FractionalPower.Functions
public import OSR.FractionalPower.Semantics
public import OSR.FractionalPower.Toolkit
public import OSR.Interp
public import OSR.Registry
public import OSR.Rubi.C4.S4.Lemmas
public import OSR.Rubi.C4.S4_1.Lemmas
public import OSR.Rubi.C4.S4_1_7.Stated
public import OSR.Rubi.Stated.Common
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.General

@[expose] public section
noncomputable section

/-! # Rubi section 4.1.7: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S4_1_7

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 4.1.7 #23: rewriting as the same integral. -/
theorem rubi417r23_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" rule56.conditions
      rule56.body rule56.result
      rule56.integrals := by
  intro env _ t hF
  simp [rule56, DefinedF, evalF, recEnv] at hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "n" = n, env "p" = p at *
  try simp only [K.pow_two, K.pow_neg_one] at *
  tauto

theorem rule56_fractional_real : rule56.HoldsF .real :=
  rubi417r23_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rule56_fractional_complex : rule56.HoldsF .complex :=
  rubi417r23_holdsF Interp.complex PowerExt.complex PowerCalc.complex

omit [CharZero 𝕜] in
/-- 4.1.7 #26: rewriting as the same integral. -/
theorem rubi417r26_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" rule63.conditions
      rule63.body rule63.result
      rule63.integrals := by
  intro env _ t hF
  simp [rule63, DefinedF, evalF, recEnv] at hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "n" = n, env "p" = p at *
  try simp only [K.pow_two, K.pow_neg_one] at *
  tauto

theorem rule63_fractional_real : rule63.HoldsF .real :=
  rubi417r26_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rule63_fractional_complex : rule63.HoldsF .complex :=
  rubi417r26_holdsF Interp.complex PowerExt.complex PowerCalc.complex

omit [CharZero 𝕜] in
/-- 4.1.7 #28: rewriting as the same integral. -/
theorem rubi417r28_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" rule70.conditions
      rule70.body rule70.result
      rule70.integrals := by
  intro env _ t hF
  simp [rule70, DefinedF, evalF, recEnv] at hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "n" = n, env "p" = p at *
  try simp only [K.pow_two, K.pow_neg_one] at *
  tauto

theorem rule70_fractional_real : rule70.HoldsF .real :=
  rubi417r28_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rule70_fractional_complex : rule70.HoldsF .complex :=
  rubi417r28_holdsF Interp.complex PowerExt.complex PowerCalc.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology

/-- 4.1.7 #24: `cos^m = (1 - sin²)^(m/2)` for `m/2` a positive integer. -/
theorem rule60_fractional_real : rule60.HoldsF .real := by
  have K := PowerCalc.real
  change AntiderivRecHoldsF Interp.real PowerExt.real "x" rule60.conditions
    rule60.body rule60.result
      rule60.integrals
  intro env hcs t hF
  simp [rule60, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "m" = m,
    env "n" = n at *
  simp only [K.pow_neg_one, K.pow_two, Toolkit.real_pow_eq, Toolkit.real_powDefined_iff, S4_1.sin_r, S4_1.cos_r] at *
  obtain ⟨⟨k, hk⟩, -, -⟩ := hcs
  rw [Interp.real.toInt?_eq] at hk
  obtain rfl : m = 2 * (k : ℝ) := by linarith
  obtain ⟨hC, hS, hA⟩ := hF
  refine ⟨⟨hC.mono fun x h => Or.inl (by
    rw [S4_1.one_sub_sin]
    exact lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 (Toolkit.base_ne_zero_of_powDefined h)))), hS, hA⟩,
    fun Φ i1 => i1.congr_deriv ?_⟩
  rw [S4_1.one_sub_sin, S4.pow_two_mul, show 2 * (k : ℝ) * 2⁻¹ = k by ring]

end

end OSR.Rubi.S4_1_7
