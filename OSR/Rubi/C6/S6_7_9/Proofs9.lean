module

public import OSR.Rubi.C6.S6_7_9.Stated
public import OSR.FractionalPower.WithExt
public import OSR.Toolkit.LawsWithHeads
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.SubstitutionRule

@[expose] public section
noncomputable section

/-! # Rubi section 6.7.9: `(e + f x)^m cosh(c + d x) / (a + b sinh(c + d x))` as two integrals

With `E = e^(c + d x)` and `r² = a² + b²`,
`cosh / (a + b sinh) = -1/b + E / (a - r + b E) + E / (a + r + b E)`. -/

namespace OSR.Rubi.S6_7_9

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

/-- Partial fractions in `E`: `s = (E - E⁻¹)/2`, `k = (E + E⁻¹)/2`, and `σ = 1`; or `s` and `k` exchanged and
`σ = -1`. -/
theorem partial_fractions [CharZero 𝕜] {a b r E s k σ : 𝕜} (hb : b ≠ 0) (hE : E ≠ 0) (hr : r ^ 2 = a ^ 2 + σ * b ^ 2)
    (hs : s = (E - σ * E⁻¹) * 2⁻¹) (hk : k = (E + σ * E⁻¹) * 2⁻¹) (h : a + b * s ≠ 0) :
    a + -r + b * E ≠ 0 ∧ a + r + b * E ≠ 0 ∧
      k * (a + b * s)⁻¹ = -b⁻¹ + E * (a + -r + b * E)⁻¹ + E * (a + r + b * E)⁻¹ := by
  have e : (a + -r + b * E) * (a + r + b * E) = 2 * b * E * (a + b * s) := by
    rw [hs]
    field_simp
    linear_combination -hr
  have h0 : (a + -r + b * E) * (a + r + b * E) ≠ 0 :=
    e ▸ mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hb) hE) h
  have h1 := left_ne_zero_of_mul h0
  have h2 := right_ne_zero_of_mul h0
  refine ⟨h1, h2, ?_⟩
  have h3 : k * (a + b * s)⁻¹ = 2 * b * E * k * ((a + -r + b * E) * (a + r + b * E))⁻¹ := by
    rw [e]
    field_simp
  rw [h3, hk]
  field_simp
  linear_combination -hr

theorem rule5_recF [CharZero 𝕜] (K : PowerCalc I P) (fc : FunCalc I) :
    AntiderivRecHoldsF I P "x" rule5.conditions rule5.body rule5.result rule5.integrals := by
  intro env hcs t hF
  simp [rule5, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, recEnv, fc.sinh_def, fc.cosh_def, K.pow_neg_one,
    K.pow_ofNat] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "m" = m at *
  obtain ⟨⟨hrd, hr⟩, hm, hf, hb⟩ := hcs
  generalize I.ext.fn "r" [a, b] = r at *
  have hm' : m + 1 ≠ 0 := fun h => hm (eq_neg_of_add_eq_zero_left h)
  have H := hF.2.mono fun v hv => partial_fractions (r := r) (σ := 1) hb (fc.exp_ne (c + d * v))
    (by linear_combination hr) (s := I.fn .sinh (c + d * v)) (k := I.fn .cosh (c + d * v))
    (by rw [fc.sinh_exp]; ring) (by rw [fc.cosh_exp]; ring) (hv.elim id (K.ne_zero _ _))
  refine ⟨⟨⟨hF.1, hrd, H.mono fun v h => .inl h.1⟩, hF.1, hrd, H.mono fun v h => .inl h.2.1⟩,
    fun Φ h1 h2 => ⟨⟨hF.1.mono fun v h => K.defined_of_eq 1 h (by push_cast; ring), .inl ⟨⟨hb, hf⟩, hm'⟩⟩, ?_⟩⟩
  have hp := hF.1.self_of_nhds
  have h0 := K.ne_zero _ _ hp
  have h3 := K.hasDerivAt_affine (K.defined_of_eq 1 hp (q := m + 1) (by push_cast; ring))
  refine (((h3.mul_const _).fun_neg.fun_add h1).fun_add h2).congr_deriv ?_
  rw [mul_assoc (P.pow (e + f * t) m) (I.fn _ _), H.self_of_nhds.2.2, K.pow_eq 1 h0 (p := m) (q := m + 1)
    (by push_cast; ring), zpow_one]
  generalize (a + -r + b * I.exp (c + d * t))⁻¹ = X
  generalize (a + r + b * I.exp (c + d * t))⁻¹ = Y
  field_simp

theorem rule5_v2fractional_real : CRule.HoldsFX rule5.heads rule5 .real :=
  ⟨by simp [Supported, rule5.heads], fun E _ => rule5_recF (.realWith E) (.realWith E)⟩

theorem rule5_v2fractional_complex : CRule.HoldsFX rule5.heads rule5 .complex :=
  ⟨by simp [Supported, rule5.heads], fun E _ => rule5_recF (.complexWith E) (.complexWith E)⟩

theorem rule6_recF [CharZero 𝕜] (K : PowerCalc I P) (fc : FunCalc I) :
    AntiderivRecHoldsF I P "x" rule6.conditions rule6.body rule6.result rule6.integrals := by
  intro env hcs t hF
  simp [rule6, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, recEnv, fc.sinh_def, fc.cosh_def, K.pow_neg_one,
    K.pow_ofNat] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "m" = m at *
  obtain ⟨⟨hrd, hr⟩, hm, hf, hb⟩ := hcs
  generalize I.ext.fn "r" [a, b] = r at *
  have hm' : m + 1 ≠ 0 := fun h => hm (eq_neg_of_add_eq_zero_left h)
  have H := hF.2.mono fun v hv => partial_fractions (r := r) (σ := -1) hb (fc.exp_ne (c + d * v))
    (by linear_combination hr) (s := I.fn .cosh (c + d * v)) (k := I.fn .sinh (c + d * v))
    (by rw [fc.cosh_exp]; ring) (by rw [fc.sinh_exp]; ring) (hv.elim id (K.ne_zero _ _))
  refine ⟨⟨⟨hF.1, hrd, H.mono fun v h => .inl h.1⟩, hF.1, hrd, H.mono fun v h => .inl h.2.1⟩,
    fun Φ h1 h2 => ⟨⟨hF.1.mono fun v h => K.defined_of_eq 1 h (by push_cast; ring), .inl ⟨⟨hb, hf⟩, hm'⟩⟩, ?_⟩⟩
  have hp := hF.1.self_of_nhds
  have h0 := K.ne_zero _ _ hp
  have h3 := K.hasDerivAt_affine (K.defined_of_eq 1 hp (q := m + 1) (by push_cast; ring))
  refine (((h3.mul_const _).fun_neg.fun_add h1).fun_add h2).congr_deriv ?_
  rw [mul_assoc (P.pow (e + f * t) m) (I.fn _ _), H.self_of_nhds.2.2, K.pow_eq 1 h0 (p := m) (q := m + 1)
    (by push_cast; ring), zpow_one]
  generalize (a + -r + b * I.exp (c + d * t))⁻¹ = X
  generalize (a + r + b * I.exp (c + d * t))⁻¹ = Y
  field_simp

theorem rule6_v2fractional_real : CRule.HoldsFX rule6.heads rule6 .real :=
  ⟨by simp [Supported, rule6.heads], fun E _ => rule6_recF (.realWith E) (.realWith E)⟩

theorem rule6_v2fractional_complex : CRule.HoldsFX rule6.heads rule6 .complex :=
  ⟨by simp [Supported, rule6.heads], fun E _ => rule6_recF (.complexWith E) (.complexWith E)⟩

end

end OSR.Rubi.S6_7_9
