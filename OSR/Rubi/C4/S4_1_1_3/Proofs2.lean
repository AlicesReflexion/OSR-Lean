module

public import OSR.Calculus
public import OSR.FractionalPower.Functions
public import OSR.FractionalPower.Semantics
public import OSR.FractionalPower.Toolkit
public import OSR.Interp
public import OSR.Registry
public import OSR.Rubi.C4.S4.Lemmas
public import OSR.Rubi.C4.S4_1.Lemmas
public import OSR.Rubi.C4.S4_1_1_3.Stated
public import OSR.Rubi.Stated.Common
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.General

@[expose] public section
noncomputable section

/-! # Rubi section 4.1.1.3: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S4_1_1_3

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 4.1.1.3 #27: rewriting as the same integral. -/
theorem rubi4113r27_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" rule28.conditions
      rule28.body rule28.result
      rule28.integrals := by
  intro env _ t hF
  simp [rule28, DefinedF, evalF, recEnv] at hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "g" = g, env "m" = m, env
    "p" = p at *
  try simp only [K.pow_two, K.pow_neg_one] at *
  tauto

theorem rule28_fractional_real : rule28.HoldsF .real :=
  rubi4113r27_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rule28_fractional_complex : rule28.HoldsF .complex :=
  rubi4113r27_holdsF Interp.complex PowerExt.complex PowerCalc.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology

/-- 4.1.1.3 #26: `tan^p = sin^p / (1 - sin²)^(p/2)` for `p/2` an integer. -/
theorem rule27_fractional_real : rule27.HoldsF .real := by
  have K := PowerCalc.real
  change AntiderivRecHoldsF Interp.real PowerExt.real "x" rule27.conditions
    rule27.body rule27.result
      rule27.integrals
  intro env hcs t hF
  simp [rule27, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "m" = m,
    env "p" = p at *
  simp only [K.pow_neg_one, K.pow_two, Toolkit.real_pow_eq, Toolkit.real_powDefined_iff, S4_1.sin_r, S4_1.tan_r, S4_1.tanDef_r] at *
  obtain ⟨-, ⟨j, hj⟩, ⟨k, hk⟩⟩ := hcs
  rw [Interp.real.toInt?_eq] at hj hk
  subst hj
  obtain rfl : p = 2 * (k : ℝ) := by linarith
  obtain ⟨⟨hC, hT⟩, hA⟩ := hF
  have hs : ∀ x, Real.cos x ≠ 0 → Real.tan x ≠ 0 → Real.sin x ≠ 0 := fun x hc ht hs => by
    rw [Real.tan_eq_sin_div_cos, hs, zero_div] at ht; exact ht rfl
  have hc2 : ∀ x, Real.cos x ≠ 0 → 0 < 1 + -Real.sin x ^ 2 := fun x hc => by
    rw [S4_1.one_sub_sin]; exact lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 hc))
  have hs' : ∀ᶠ x in 𝓝 t, Real.sin (e + f * x) ≠ 0 :=
    (hC.and hT).mono fun x h => hs _ h.1 (Toolkit.base_ne_zero_of_powDefined h.2)
  have hq : ∀ᶠ x in 𝓝 t, 0 < 1 + -Real.sin (e + f * x) ^ 2 := hC.mono fun x h => hc2 _ h
  refine ⟨⟨⟨hs'.mono fun x h => Or.inr ⟨h, 2 * k, by push_cast; ring⟩, hA⟩,
    hq.mono fun x h => Or.inl h, hq.mono fun x h => Or.inl (Real.rpow_pos_of_pos h _).ne'⟩,
    fun Φ i1 => i1.congr_deriv ?_⟩
  have hc := hC.self_of_nhds
  have hsn := hs'.self_of_nhds
  rw [S4_1.one_sub_sin, show 2 * (k : ℝ) * 2⁻¹ = k by ring, S4.pow_two_mul (Real.sin _),
    S4.pow_two_mul (Real.tan _), Real.tan_eq_sin_div_cos, div_pow]
  simp only [Real.rpow_intCast]
  rw [div_zpow]
  have := zpow_ne_zero k (pow_ne_zero 2 hc)
  field_simp

end

end OSR.Rubi.S4_1_1_3
