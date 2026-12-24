module

public import OSR.Rubi.C4.S4_1_2_1.Stated5
public import OSR.Toolkit.EllipticPi
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.Elliptic

@[expose] public section
noncomputable section

/-! # Rubi section 4.1.2.1: proofs (core v2 layout, docs/core-v2.md)

`∫ 1/((a + b sin u) √(c + d sin u)) dx`, `u = e + f x`: with `θ = (u ∓ π/2)/2`,
`a + b sin u = (a ± b) (1 - n sin² θ)` and `c + d sin u = (c ± d) (1 - m sin² θ)`.  Over ℝ the
results also need `m < 1`: for `m > 1` they are not real beyond the first period, as for
`EllipticF` (section 4.1.1.1). -/

namespace OSR.Rubi.S4_1_2_1

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Rubi.Stated.Common OSR.Toolkit Filter Topology

theorem rule73_nondegenerate_v2fractional_real : CRule.HoldsFX rule73_nondegenerate.heads rule73_nondegenerate .real := by
  refine ⟨ellipticPi_supported_real, fun E hE env hcs t hF => ?_⟩
  have K := PowerCalc.realWith E
  have hv : ∀ n φ m, E.head ⟨"rubi1", "EllipticPi"⟩ [n, φ, m] = _ :=
    fun n φ m => (ReadsPi.real hE n φ m).1
  have hd : ∀ n φ m, E.headDefined ⟨"rubi1", "EllipticPi"⟩ [n, φ, m] ↔ _ :=
    fun n φ m => (ReadsPi.real hE n φ m).2
  simp [rule73_nondegenerate, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, hv, hd, K.pow_two,
    K.pow_neg_one, Interp.withExt, Interp.real, intValue?_two_real,
    intValue?_neg_one_real] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f at *
  obtain ⟨-, hab, -, hD, -, hf, -, hD'⟩ := hcs
  have hA : a + b ≠ 0 := fun h => hab (by linear_combination (a - b) * h)
  replace hD : 0 < c + d := by linarith
  obtain ⟨h1, h2⟩ := hF
  have hu : ∀ v, 2⁻¹ * (e + -(Real.pi * 2⁻¹) + f * v) = 2⁻¹ * (e + f * v - Real.pi * 2⁻¹) := fun v => by ring
  have hsin : ∀ v, Real.sin (e + f * v) =
      1 - 2 * Real.sin (2⁻¹ * (e + f * v - Real.pi * 2⁻¹)) ^ 2 := fun v =>
    (EllipticCalc.real E).sin_sub (e + f * v)
  have hn : 2 * b * (a + b)⁻¹ ≠ 1 := fun h => hab (by
    field_simp at h
    linear_combination (-(a + b)) * h)
  have hm : 2 * d * (c + d)⁻¹ < 1 := by
    rw [← div_eq_mul_inv, div_lt_one hD]
    linarith
  obtain ⟨g1, g2⟩ := affine_Pi (e := 2⁻¹ * (e + -(Real.pi * 2⁻¹))) (f := 2⁻¹ * f) (t := t)
    (g := fun v => 2⁻¹ * (e + -(Real.pi * 2⁻¹) + f * v)) (w := fun v => a + b * Real.sin (e + f * v))
    (s := fun v => c + d * Real.sin (e + f * v)) hA hD hn hm (fun v => by ring)
    (fun v => by
      beta_reduce
      rw [hu, hsin]
      change _ = (a + b) * (1 - 2 * b * (a + b)⁻¹ * Real.sin _ ^ 2)
      field_simp
      ring)
    (fun v => by
      beta_reduce
      rw [hu, hsin]
      change _ = (c + d) * (1 - 2 * d * (c + d)⁻¹ * Real.sin _ ^ 2)
      have := hD.ne'
      field_simp
      ring)
    (h2.mono fun v hv => left_ne_zero_of_mul (K.ne_of_closed_neg_one (hv.imp_left fun h => mul_ne_zero h.1 h.2)))
  have hD0 := (Real.sqrt_pos.2 hD).ne'
  have h3 := K.ne_of_closed_neg_one (h2.self_of_nhds.imp_left fun h => mul_ne_zero h.1 h.2)
  have h4 := left_ne_zero_of_mul h3
  have h5 := right_ne_zero_of_mul h3
  refine ⟨⟨⟨hD.le, Or.inl ⟨⟨hf, hA⟩, hD0⟩⟩, ⟨Or.inl hA, Or.inl hD.ne'⟩, g1⟩,
    (g2.const_mul (2 * ((√(c + d))⁻¹ * ((a + b)⁻¹ * f⁻¹)))).congr_deriv ?_⟩
  field_simp

theorem rule74_nondegenerate_v2fractional_real : CRule.HoldsFX rule74_nondegenerate.heads rule74_nondegenerate .real := by
  refine ⟨ellipticPi_supported_real, fun E hE env hcs t hF => ?_⟩
  have K := PowerCalc.realWith E
  have hv : ∀ n φ m, E.head ⟨"rubi1", "EllipticPi"⟩ [n, φ, m] = _ :=
    fun n φ m => (ReadsPi.real hE n φ m).1
  have hd : ∀ n φ m, E.headDefined ⟨"rubi1", "EllipticPi"⟩ [n, φ, m] ↔ _ :=
    fun n φ m => (ReadsPi.real hE n φ m).2
  simp [rule74_nondegenerate, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, hv, hd, K.pow_two,
    K.pow_neg_one, Interp.withExt, Interp.real, intValue?_two_real,
    intValue?_neg_one_real] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f at *
  obtain ⟨-, hab, -, hD, -, hf, -, hD'⟩ := hcs
  have hA : a + -b ≠ 0 := fun h => hab (by linear_combination (a + b) * h)
  replace hD : 0 < c + -d := by linarith
  obtain ⟨h1, h2⟩ := hF
  have hu : ∀ v, 2⁻¹ * (e + Real.pi * 2⁻¹ + f * v) = 2⁻¹ * (e + f * v + Real.pi * 2⁻¹) := fun v => by ring
  have hsin : ∀ v, Real.sin (e + f * v) =
      -1 + 2 * Real.sin (2⁻¹ * (e + f * v + Real.pi * 2⁻¹)) ^ 2 := fun v =>
    (EllipticCalc.real E).sin_add (e + f * v)
  have hn : -(2 * b * (a + -b)⁻¹) ≠ 1 := fun h => hab (by
    field_simp at h
    linear_combination (-(a + -b)) * h)
  have hm : -(2 * d * (c + -d)⁻¹) < 1 := by
    rw [← neg_mul]; rw [← div_eq_mul_inv, div_lt_one hD]
    linarith
  obtain ⟨g1, g2⟩ := affine_Pi (e := 2⁻¹ * (e + Real.pi * 2⁻¹)) (f := 2⁻¹ * f) (t := t)
    (g := fun v => 2⁻¹ * (e + Real.pi * 2⁻¹ + f * v)) (w := fun v => a + b * Real.sin (e + f * v))
    (s := fun v => c + d * Real.sin (e + f * v)) hA hD hn hm (fun v => by ring)
    (fun v => by
      beta_reduce
      rw [hu, hsin]
      change _ = (a + -b) * (1 - -(2 * b * (a + -b)⁻¹) * Real.sin _ ^ 2)
      field_simp
      ring)
    (fun v => by
      beta_reduce
      rw [hu, hsin]
      change _ = (c + -d) * (1 - -(2 * d * (c + -d)⁻¹) * Real.sin _ ^ 2)
      have := hD.ne'
      field_simp
      ring)
    (h2.mono fun v hv => left_ne_zero_of_mul (K.ne_of_closed_neg_one (hv.imp_left fun h => mul_ne_zero h.1 h.2)))
  have hD0 := (Real.sqrt_pos.2 hD).ne'
  have h3 := K.ne_of_closed_neg_one (h2.self_of_nhds.imp_left fun h => mul_ne_zero h.1 h.2)
  have h4 := left_ne_zero_of_mul h3
  have h5 := right_ne_zero_of_mul h3
  refine ⟨⟨⟨by linarith, Or.inl ⟨⟨hf, hA⟩, hD0⟩⟩, ⟨Or.inl hA, Or.inl hD.ne'⟩, g1⟩,
    (g2.const_mul (2 * ((√(c + -d))⁻¹ * ((a + -b)⁻¹ * f⁻¹)))).congr_deriv ?_⟩
  field_simp

end

end OSR.Rubi.S4_1_2_1
