module

public import OSR.Rubi.C1.S1_1_2_5.Stated3
public import OSR.Toolkit.EllipticPi
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.EllipticRoot
public import OSR.FractionalPower.WithExt

@[expose] public section
noncomputable section

/-! # Rubi section 1.1.2.5: proofs (core v2 layout, docs/core-v2.md)

`∫ 1/((a + b x²) √(c + d x²) √(e + f x²)) dx` for `c, e > 0` and `d/c < 0`.  With
`y = √(-d/c) x`, `a + b x² = a (1 - n y²)` for `n = b c/(a d)` and `e + f x² = e (1 - m y²)` for
`m = c f/(d e)`.  The result also holds past the poles of the integrand, where `EllipticPi` is a
principal value. -/

namespace OSR.Rubi.S1_1_2_5

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Rubi.Stated.Common OSR.Toolkit Filter Topology

theorem rule17_v2fractional_real : CRule.HoldsFX rule17.heads rule17 .real := by
  refine ⟨ellipticPi_supported_real, fun E hE env hcs t hF => ?_⟩
  have K := PowerCalc.realWith E
  have hv : ∀ n φ m, E.head ⟨"rubi1", "EllipticPi"⟩ [n, φ, m] = _ :=
    fun n φ m => (ReadsPi.real hE n φ m).1
  have hd : ∀ n φ m, E.headDefined ⟨"rubi1", "EllipticPi"⟩ [n, φ, m] ↔ _ :=
    fun n φ m => (ReadsPi.real hE n φ m).2
  simp [rule17, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, hv, hd, K.pow_two,
    K.pow_neg_one, Interp.withExt, Interp.real, intValue?_two_real,
    intValue?_neg_one_real] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f at *
  obtain ⟨hr, hc, he, ha⟩ := hcs
  have hdc : d * c⁻¹ < 0 :=
    neg_pos.1 (Real.sqrt_pos.1 (lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hr.2)))
  have hd0 : d ≠ 0 := by
    rintro rfl
    simp at hdc
  have hq : 0 < √(-(d * c⁻¹)) := Real.sqrt_pos.2 (by linarith)
  have hq2 : √(-(d * c⁻¹)) ^ 2 = -(d * c⁻¹) := Real.sq_sqrt (by linarith)
  generalize √(-(d * c⁻¹)) = q at *
  obtain ⟨⟨h1, h2⟩, h3⟩ := hF
  have hw : ∀ v, a + b * v ^ 2 = a * (1 - b * c * (d⁻¹ * a⁻¹) * (q * v) ^ 2) := fun v => by
    rw [mul_pow, hq2]; field_simp; ring
  have hr : ∀ v, c + d * v ^ 2 = c * (1 - (q * v) ^ 2) := fun v => by
    rw [mul_pow, hq2]; field_simp; ring
  have hs : ∀ v, e + f * v ^ 2 = e * (1 - c * f * (e⁻¹ * d⁻¹) * (q * v) ^ 2) := fun v => by
    rw [mul_pow, hq2]; field_simp; ring
  have h : ∀ᶠ v in 𝓝 t, a + b * v ^ 2 ≠ 0 ∧ 0 < c + d * v ^ 2 ∧ 0 < e + f * v ^ 2 := by
    filter_upwards [h1, h2, h3] with v g1 g2 g3
    have g := K.ne_of_closed_neg_one (g3.imp_left fun h =>
      mul_ne_zero (mul_ne_zero h.1.1 h.1.2) h.2)
    have g4 := left_ne_zero_of_mul g
    exact ⟨left_ne_zero_of_mul g4, Real.sqrt_pos.1 (lt_of_le_of_ne (Real.sqrt_nonneg _)
      (right_ne_zero_of_mul g4).symm), Real.sqrt_pos.1 (lt_of_le_of_ne (Real.sqrt_nonneg _)
      (right_ne_zero_of_mul g).symm)⟩
  obtain ⟨g1, g2, g3⟩ := arcsin_Pi ha hc he hw hr hs h
  have hc0 := (Real.sqrt_pos.2 hc).ne'
  have he0 := (Real.sqrt_pos.2 he).ne'
  refine ⟨⟨⟨⟨⟨hc.le, he.le⟩, Or.inl hc.ne', hdc.le⟩, Or.inl ⟨⟨⟨ha, hc0⟩, he0⟩, hq.ne'⟩⟩,
    ⟨Or.inl ⟨ha, hd0⟩, ⟨⟨Or.inl hc.ne', hdc.le⟩, g1.mono fun _ h => h.1, g1.mono fun _ h => h.2⟩,
      Or.inl ⟨hd0, he.ne'⟩⟩, g2⟩,
    (g3.const_mul (q⁻¹ * ((√e)⁻¹ * ((√c)⁻¹ * a⁻¹)))).congr_deriv ?_⟩
  field_simp

end

end OSR.Rubi.S1_1_2_5
