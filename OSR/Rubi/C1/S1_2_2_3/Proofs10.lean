module

public import OSR.Rubi.C1.S1_2_2_3.Stated4
public import OSR.Toolkit.EllipticPi
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.LawsWithHeads
public import OSR.Toolkit.EllipticRoot
public import OSR.FractionalPower.WithExt

@[expose] public section
noncomputable section

/-! # Rubi section 1.2.2.3: proofs (core v2 layout, docs/core-v2.md)

`∫ 1/((d + e x²) √(a + c x⁴)) dx` for `a > 0` and `c/a < 0`.  With `q = (-c/a)^(1/4)` and
`y = q x`, `a + c x⁴ = a (1 - y²) (1 + y²)` and `d + e x² = d (1 - n y²)` for `n = -e/(d q²)`. -/

namespace OSR.Rubi.S1_2_2_3

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Rubi.Stated.Common OSR.Toolkit Filter Topology

theorem rule85_v2fractional_real : CRule.HoldsFX rule85.heads rule85 .real := by
  refine ⟨ellipticPi_supported_real, fun E hE env hcs t hF => ?_⟩
  have K := PowerCalc.realWith E
  have hv : ∀ n φ m, E.head ⟨"rubi1", "EllipticPi"⟩ [n, φ, m] = _ :=
    fun n φ m => (ReadsPi.real hE n φ m).1
  have hd : ∀ n φ m, E.headDefined ⟨"rubi1", "EllipticPi"⟩ [n, φ, m] ↔ _ :=
    fun n φ m => (ReadsPi.real hE n φ m).2
  simp [rule85, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, hv, hd, K.pow_two,
    K.pow_neg_one, Interp.withExt, Interp.real, intValue?_two_real,
    intValue?_neg_one_real] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e at *
  obtain ⟨hr, ha, hd0⟩ := hcs
  have hk : 0 < -(c * a⁻¹) :=
    Real.sqrt_pos.1 (lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hr.2))
  have hkd : (PowerExt.realWith E).powDefined (-(c * a⁻¹)) 4⁻¹ := Or.inl hk
  obtain ⟨s, hs0, -, -, -, hs4, hsn⟩ := (EllipticRoot.real E).quarters (PowerAlg.realWith E)
    (u := -(c * a⁻¹)) ⟨intValue?_two_real, hk.le⟩ hk.ne'
  have hsn := hsn 1
  simp only [Int.cast_one, one_mul, zpow_one] at hsn
  have h4 : ∀ x : ℝ, (PowerExt.realWith E).pow x 4 = x ^ 4 := fun x => by
    simpa using K.pow_int x 4
  simp only [hsn, h4] at hF ⊢
  obtain ⟨⟨-, h1⟩, h2⟩ := hF
  have hp : ∀ v, a + c * v ^ 4 = a * (1 - (s * v) ^ 2) * (1 - -1 * (s * v) ^ 2) := fun v => by
    have : c = -(a * s ^ 4) := by rw [← hs4]; field_simp
    rw [this]; ring
  have h : ∀ᶠ v in 𝓝 t, d + e * v ^ 2 ≠ 0 ∧ 0 < 1 * (1 - (s * v) ^ 2) ∧
      0 < a * (1 - -1 * (s * v) ^ 2) := by
    filter_upwards [h1, h2] with v g1 g2
    have g := K.ne_of_closed_neg_one (g2.imp_left fun h => mul_ne_zero h.1 h.2)
    have g3 := Real.sqrt_pos.1 (lt_of_le_of_ne (Real.sqrt_nonneg _) (right_ne_zero_of_mul g).symm)
    have g4 : 0 < 1 - -1 * (s * v) ^ 2 := by nlinarith [sq_nonneg (s * v)]
    rw [hp] at g3
    refine ⟨left_ne_zero_of_mul g, ?_, mul_pos ha g4⟩
    rw [one_mul]
    exact pos_of_mul_pos_right (pos_of_mul_pos_left g3 g4.le) ha.le
  obtain ⟨g1, g2, g3⟩ := arcsin_Pi (n := -(e * ((s ^ 2)⁻¹ * d⁻¹))) hd0 one_pos ha
    (fun v => by field_simp; ring) (fun _ => rfl) (fun _ => rfl) h
  obtain ⟨-, h5, h6⟩ := h.self_of_nhds
  have ha0 := (Real.sqrt_pos.2 ha).ne'
  refine ⟨⟨⟨⟨ha.le, Or.inl ha.ne', Or.inr hkd⟩, Or.inl ⟨⟨hd0, ha0⟩, hs0⟩⟩,
    ⟨⟨⟨Or.inl ha.ne', Or.inr hkd⟩, Or.inl ⟨hd0, hs0⟩⟩, ⟨Or.inl ha.ne', Or.inr hkd⟩,
      g1.mono fun _ h => h.1, g1.mono fun _ h => h.2⟩, g2⟩,
    (g3.const_mul (s⁻¹ * ((√a)⁻¹ * d⁻¹))).congr_deriv ?_⟩
  rw [hp, show a * (1 - (s * t) ^ 2) * (1 - -1 * (s * t) ^ 2) =
    1 * (1 - (s * t) ^ 2) * (a * (1 - -1 * (s * t) ^ 2)) by ring, Real.sqrt_mul h5.le, Real.sqrt_one]
  have := (Real.sqrt_pos.2 h5).ne'
  have := (Real.sqrt_pos.2 h6).ne'
  field_simp

end

end OSR.Rubi.S1_2_2_3
